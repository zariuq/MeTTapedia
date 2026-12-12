module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeHOTG

public meta import Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeHOTG
import all Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeHOTG
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
import Mathlib.Data.List.Nodup
import all Init.Data.List.Pairwise
@[expose] public section

/-!
# Resident live Megalodon / HOTG proof store and `LiveGuestViews` adapter

This module models the resident live theorem store (`mg_live.inc`) for Megalodon
and HOTG over one shared store of interned syntax (`types`, `terms`, `contexts`)
and distinct proof occurrences (`proofs`), exposing the exact `LiveGuestViews.Machine`
interface so DAG, flat-register, and frame-stack calling conventions inherit
`LiveGuestViews.triangle` and `LiveGuestViews.interleaving` directly.

Key invariants and results:
- **Exact resource-vs-refusal separation**: logical errors (bad handles, wrong
  context, ill-typed term, mismatched connective, unequal normal forms, non-fresh
  or content-hash local names) return `.error .refused`; fuel exhaustion in
  normalization or delta-unfolding returns `.error .incomplete`.
- **Distinct proof occurrences & chronological grant support**: every inference,
  imported grant, and published theorem appends a distinct proof ID with ordered
  proof parents (`PORTS`). `support s id` computes the strictly ascending list of
  ancestor grant handles (`SUPPORT`), preserved across `PUBLISH` and `KNOWN`
  reuse of previously published theorems.
- **Soundness (`handle_sound`)**: every proof handle in a valid store (across
  manifest loading, arbitrary interleaved DAG/flat/frame inferences, `DEFINE`,
  and `PUBLISH`) denotes a derivation in `MathdataKernel.inferProof` at a finite
  common fuel bound in the store's current environment.
- **Witnessed completeness (`source_to_live`)**: under explicit hypotheses
  (registered named facts, well-formed type arguments, supported context
  hypotheses, and sufficient fuel), every `ProofJudgment.Proves` derivation
  compiles into an actual `LiveRun` trace using `LiveGuestViews.invoke` in any
  chosen view (DAG, flat, or frames) and issues a handle denoting `(ctx, prop)`.
-/

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeStore

open Mettapedia.Languages.Megalodon
open MathdataKernel ProofJudgment NativeAdmission NativeSupport EnvironmentDependency
open NativeProofEnvironment FuelledConversionProfile
open Mettapedia.Logic.TierZero.LiveGuestViews
open Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeHOTG

/-! ## 1. Array helper & store data model -/

private theorem array_getElem?_push_lt_eq {α : Type} (a : Array α) (x : α) {i : Nat}
    (hlt : i < a.size) : (a.push x)[i]? = a[i]? := by
  rw [Array.getElem?_push_lt hlt, Array.getElem?_eq_getElem hlt]

def emptyCtx : Context := ⟨0, [], []⟩

/-- Proof-occurrence rule tag matching `mg_live.inc`. -/
inductive ProofRule where
  | hyp (index : Nat)
  | known (name : Name)
  | termApp (argTermId : Nat)
  | proofApp
  | termLam (typeId : Nat)
  | proofLam (propTermId : Nat)
  | typeApp (typeId : Nat)
  | typeLam
  | grant (name : Name)
  | publish (name : Name)
  deriving DecidableEq, Repr

/-- Name bound by a top-level grant or published theorem occurrence, if any. -/
def ProofRule.publishedName? : ProofRule → Option Name
  | .grant name | .publish name => some name
  | _ => none

def ProofRule.isGrant : ProofRule → Bool
  | .grant _ => true
  | _ => false

/-- One distinct issued proof occurrence in the resident store. -/
structure ProofRow where
  rule : ProofRule
  context : Context
  proposition : Tm
  displayProp : Tm
  parents : List Nat
  deriving DecidableEq, Repr

/-- Resident live Megalodon / HOTG store shared across all Tier-0 views. -/
structure Store where
  authority : Authority
  env : Environment
  fuel : Nat
  types : Array Tp := #[]
  terms : Array Tm := #[]
  contexts : Array Context := #[emptyCtx]
  proofs : Array ProofRow := #[]
  namedProofs : List (Name × Nat) := []
  deriving DecidableEq, Repr

def Store.empty (authority : Authority) (initial : Environment := egalInitialEnv) (fuel : Nat) :
    Store :=
  { authority, env := initial, fuel }

def lookupNamedProofList : List (Name × Nat) → Name → Option Nat
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else lookupNamedProofList rest name

def Store.lookupNamedProof (s : Store) (name : Name) : Option Nat :=
  lookupNamedProofList s.namedProofs name

/-- The eight live Megalodon natural-deduction inference operations exposed through
`LiveGuestViews.Machine`. -/
inductive Op where
  | hyp
  | known
  | termApp
  | proofApp
  | termLam
  | proofLam
  | typeApp
  | typeLam
  deriving DecidableEq, Repr

/-- Operand signatures matching `tcalc/mg_live.inc`'s `INFER` commands. -/
def signature : Op → List PortSort
  | .hyp => [.context, .number]
  | .known => [.context, .proof]
  | .termApp => [.context, .proof, .term]
  | .proofApp => [.context, .proof, .proof]
  | .termLam => [.context, .type, .proof]
  | .proofLam => [.context, .term, .proof]
  | .typeApp => [.context, .proof, .type]
  | .typeLam => [.context, .proof]

/-! ## 2. Interned syntax & context operations -/

def findIdxAux {α : Type} [DecidableEq α] (arr : Array α) (x : α) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
      match findIdxAux arr x k with
      | some i => some i
      | none => if arr[k]? = some x then some k else none

private theorem findIdxAux_sound {α : Type} [DecidableEq α] (arr : Array α) (x : α) :
    ∀ n i, findIdxAux arr x n = some i → arr[i]? = some x
  | 0, _, h => by simp [findIdxAux] at h
  | k + 1, i, h => by
      simp only [findIdxAux] at h
      cases hprev : findIdxAux arr x k with
      | some j =>
          rw [hprev] at h
          cases Option.some.inj h
          exact findIdxAux_sound arr x k i hprev
      | none =>
          rw [hprev] at h
          by_cases heq : arr[k]? = some x
          · simp only [heq, ↓reduceIte, Option.some.injEq] at h
            subst h; exact heq
          · simp [heq] at h

def internArray {α : Type} [DecidableEq α] (arr : Array α) (x : α) : Array α × Nat :=
  match findIdxAux arr x arr.size with
  | some i => (arr, i)
  | none => (arr.push x, arr.size)

theorem internArray_get {α : Type} [DecidableEq α] (arr : Array α) (x : α) :
    (internArray arr x).1[(internArray arr x).2]? = some x := by
  unfold internArray
  cases h : findIdxAux arr x arr.size with
  | some i => exact findIdxAux_sound arr x arr.size i h
  | none => simp

theorem internArray_preserves {α : Type} [DecidableEq α] (arr : Array α) (x : α)
    {i : Nat} {y : α} (h : arr[i]? = some y) :
    (internArray arr x).1[i]? = some y := by
  unfold internArray
  cases hfind : findIdxAux arr x arr.size with
  | some _ => exact h
  | none =>
      have hlt : i < arr.size := (Array.getElem?_eq_some_iff.mp h).1
      rw [array_getElem?_push_lt_eq arr x hlt]
      exact h

def Store.internType (s : Store) (tp : Tp) : Store × Nat :=
  let (types', id) := internArray s.types tp
  ({ s with types := types' }, id)

def Store.internTerm (s : Store) (tm : Tm) : Store × Nat :=
  let (terms', id) := internArray s.terms tm
  ({ s with terms := terms' }, id)

def Store.internContext (s : Store) (ctx : Context) : Store × Nat :=
  let (contexts', id) := internArray s.contexts ctx
  ({ s with contexts := contexts' }, id)

theorem Store.internType_get (s : Store) (tp : Tp) :
    (s.internType tp).1.types[(s.internType tp).2]? = some tp :=
  internArray_get s.types tp

theorem Store.internTerm_get (s : Store) (tm : Tm) :
    (s.internTerm tm).1.terms[(s.internTerm tm).2]? = some tm :=
  internArray_get s.terms tm

theorem Store.internContext_get (s : Store) (ctx : Context) :
    (s.internContext ctx).1.contexts[(s.internContext ctx).2]? = some ctx :=
  internArray_get s.contexts ctx

/-- `BIND c A`: extend context `c` with a well-formed term binder `A`. -/
def Store.bindTerm (s : Store) (ctxId typeId : Nat) : Result (Store × Nat) :=
  match s.contexts[ctxId]?, s.types[typeId]? with
  | some ctx, some tp =>
      if tp.plainWellFormed ctx.typeDepth then
        .ok (s.internContext (ctx.termBinder tp))
      else .error .refused
  | _, _ => .error .refused

/-- `TYPEBIND c`: extend an empty term/hypothesis context with a type binder. -/
def Store.bindType (s : Store) (ctxId : Nat) : Result (Store × Nat) :=
  match s.contexts[ctxId]? with
  | some ctx =>
      if ctx.terms.isEmpty && ctx.hypotheses.isEmpty then
        .ok (s.internContext ctx.typeBinder)
      else .error .refused
  | none => .error .refused

/-- `ASSUME c t`: extend context `c` with a normalized proposition hypothesis.
Separates ill-typed terms (`.refused`) from normalization exhaustion (`.incomplete`). -/
def Store.assumeProp (s : Store) (ctxId termId : Nat) : Result (Store × Nat) :=
  match s.contexts[ctxId]?, s.terms[termId]? with
  | some ctx, some tm =>
      if inferTerm s.env ctx.typeDepth ctx.terms tm = some .prop then
        match checkNorm s.env s.fuel tm with
        | .ok norm => .ok (s.internContext (ctx.proofBinder norm))
        | .error e => .error e
      else .error .refused
  | _, _ => .error .refused

/-! ## 3. Chronological grant support (`SUPPORT`) and ordered parents (`PORTS`) -/

/-- Merge two strictly ascending lists of handles without duplicates. -/
def mergeSorted : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
      if x < y then x :: mergeSorted xs (y :: ys)
      else if y < x then y :: mergeSorted (x :: xs) ys
      else x :: mergeSorted xs ys

theorem mem_mergeSorted {xs ys : List Nat} {z : Nat} :
    z ∈ mergeSorted xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  fun_induction mergeSorted xs ys with
  | case1 ys => simp
  | case2 xs => simp
  | case3 x xs y ys hlt ih => simp only [List.mem_cons, ih]; tauto
  | case4 x xs y ys hge hlt ih => simp only [List.mem_cons, ih]; tauto
  | case5 x xs y ys hge1 hge2 ih =>
      have heq : x = y := Nat.le_antisymm (Nat.not_lt.mp hge2) (Nat.not_lt.mp hge1)
      subst heq
      simp only [List.mem_cons, ih]; tauto

theorem pairwise_lt_mergeSorted {xs ys : List Nat}
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·)) :
    (mergeSorted xs ys).Pairwise (· < ·) := by
  fun_induction mergeSorted xs ys with
  | case1 ys => exact hy
  | case2 xs => exact hx
  | case3 x xs y ys hlt ih =>
      rw [List.pairwise_cons] at hx ⊢
      refine ⟨?_, ih hx.2 hy⟩
      intro z hz
      rcases mem_mergeSorted.mp hz with h1 | h2
      · exact hx.1 z h1
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact hlt
        · exact Nat.lt_trans hlt ((List.pairwise_cons.mp hy).1 z h2')
  | case4 x xs y ys hge hlt ih =>
      rw [List.pairwise_cons] at hy ⊢
      refine ⟨?_, ih hx hy.2⟩
      intro z hz
      rcases mem_mergeSorted.mp hz with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | h1'
        · exact hlt
        · exact Nat.lt_trans hlt ((List.pairwise_cons.mp hx).1 z h1')
      · exact hy.1 z h2
  | case5 x xs y ys hge1 hge2 ih =>
      have heq : x = y := Nat.le_antisymm (Nat.not_lt.mp hge2) (Nat.not_lt.mp hge1)
      subst heq
      rw [List.pairwise_cons] at hx hy ⊢
      refine ⟨?_, ih hx.2 hy.2⟩
      intro z hz
      rcases mem_mergeSorted.mp hz with h1 | h2
      · exact hx.1 z h1
      · exact hy.1 z h2

/-- Chronological (strictly ascending) grant support of proof handle `id`,
computing ancestor `.grant` occurrences by structural descent on `id`. -/
def supportAux (proofs : Array ProofRow) : Nat → List Nat
  | id =>
      match proofs[id]? with
      | none => []
      | some row =>
          let fromParents := row.parents.foldl
            (fun acc p => if _ : p < id then mergeSorted acc (supportAux proofs p) else acc)
            []
          if row.rule.isGrant then mergeSorted fromParents [id] else fromParents
termination_by id => id

def Store.support (s : Store) (id : Nat) : List Nat :=
  supportAux s.proofs id

/-- Ordered proof parents (`PORTS`) of a proof handle. -/
def Store.ports (s : Store) (id : Nat) : Option (ProofRule × List Nat) :=
  (s.proofs[id]?).map fun r => (r.rule, r.parents)

private theorem foldl_mergeSorted_pairwise {proofs : Array ProofRow} {id : Nat}
    (ih : ∀ p, p < id → (supportAux proofs p).Pairwise (· < ·))
    (ps : List Nat) (acc : List Nat) (hacc : acc.Pairwise (· < ·)) :
    (ps.foldl (fun a p => if _ : p < id then mergeSorted a (supportAux proofs p) else a) acc).Pairwise
      (· < ·) := by
  induction ps generalizing acc with
  | nil => exact hacc
  | cons p rest ihp =>
      simp only [List.foldl_cons]
      by_cases hlt : p < id
      · simp only [hlt, ↓reduceDIte]
        exact ihp _ (pairwise_lt_mergeSorted hacc (ih p hlt))
      · simp only [hlt, ↓reduceDIte]
        exact ihp _ hacc

/-- `support s id` is always strictly ascending (chronological grant ID order). -/
theorem supportAux_pairwise (proofs : Array ProofRow) :
    ∀ id, (supportAux proofs id).Pairwise (· < ·) := by
  intro id
  induction id using Nat.strong_induction_on with
  | ind id ih =>
      rw [supportAux.eq_def]
      dsimp only
      cases hrow : proofs[id]? with
      | none => simp
      | some row =>
          have hfp := foldl_mergeSorted_pairwise ih row.parents [] List.Pairwise.nil
          cases hgr : row.rule.isGrant
          · simpa [hgr] using hfp
          · simpa [hgr] using pairwise_lt_mergeSorted hfp (List.pairwise_singleton _ id)

theorem Store.support_sorted (s : Store) (id : Nat) : (s.support id).Pairwise (· < ·) :=
  supportAux_pairwise s.proofs id

private theorem foldl_mergeSorted_only_grants {proofs : Array ProofRow} {id : Nat}
    (ih : ∀ p, p < id → ∀ g ∈ supportAux proofs p,
      ∃ r, proofs[g]? = some r ∧ r.rule.isGrant = true)
    (ps : List Nat) (acc : List Nat)
    (hacc : ∀ g ∈ acc, ∃ r, proofs[g]? = some r ∧ r.rule.isGrant = true) :
    ∀ g ∈ ps.foldl (fun a p => if _ : p < id then mergeSorted a (supportAux proofs p) else a) acc,
      ∃ r, proofs[g]? = some r ∧ r.rule.isGrant = true := by
  induction ps generalizing acc with
  | nil => exact hacc
  | cons p rest ihp =>
      simp only [List.foldl_cons]
      by_cases hlt : p < id
      · simp only [hlt, ↓reduceDIte]
        apply ihp
        intro g hg
        rcases mem_mergeSorted.mp hg with h1 | h2
        · exact hacc g h1
        · exact ih p hlt g h2
      · simp only [hlt, ↓reduceDIte]
        exact ihp acc hacc

/-- Every handle returned by `support s id` is an actual `.grant` occurrence. -/
theorem supportAux_only_grants (proofs : Array ProofRow) :
    ∀ id g, g ∈ supportAux proofs id → ∃ r, proofs[g]? = some r ∧ r.rule.isGrant = true := by
  intro id
  induction id using Nat.strong_induction_on with
  | ind id ih =>
      intro g hg
      rw [supportAux.eq_def] at hg
      dsimp only at hg
      cases hrow : proofs[id]? with
      | none => simp [hrow] at hg
      | some row =>
          simp only [hrow] at hg
          have hfp := foldl_mergeSorted_only_grants ih row.parents [] (by simp)
          cases hgr : row.rule.isGrant with
          | false =>
              simp only [hgr, Bool.false_eq_true, ↓reduceIte] at hg
              exact hfp g hg
          | true =>
              simp only [hgr, ↓reduceIte] at hg
              rcases mem_mergeSorted.mp hg with h1 | h2
              · exact hfp g h1
              · rcases List.mem_singleton.mp h2 with rfl
                exact ⟨row, hrow, hgr⟩

theorem Store.support_only_grants (s : Store) (id g : Nat) (hmem : g ∈ s.support id) :
    ∃ r, s.proofs[g]? = some r ∧ r.rule.isGrant = true :=
  supportAux_only_grants s.proofs id g hmem

/-- Appending a new proof occurrence never changes the support of earlier handles. -/
theorem supportAux_push_lt (proofs : Array ProofRow) (newRow : ProofRow) :
    ∀ id, id < proofs.size → supportAux (proofs.push newRow) id = supportAux proofs id := by
  intro id
  induction id using Nat.strong_induction_on with
  | ind id ih =>
      intro hlt
      rw [supportAux.eq_def, supportAux.eq_def]
      dsimp only
      rw [array_getElem?_push_lt_eq proofs newRow hlt]
      cases hrow : proofs[id]? with
      | none => rfl
      | some row =>
          have hfold : ∀ (ps : List Nat) (acc : List Nat),
              ps.foldl (fun a p => if _ : p < id then mergeSorted a (supportAux (proofs.push newRow) p) else a) acc =
              ps.foldl (fun a p => if _ : p < id then mergeSorted a (supportAux proofs p) else a) acc := by
            intro ps
            induction ps with
            | nil => intro acc; rfl
            | cons p rest ihr =>
                intro acc
                simp only [List.foldl_cons]
                by_cases hp : p < id
                · simp only [hp, ↓reduceDIte]
                  rw [ih p hp (Nat.lt_trans hp hlt)]
                  exact ihr _
                · simp only [hp, ↓reduceDIte]
                  exact ihr _
          dsimp only
          rw [hfold]

/-- For a non-grant occurrence with a single parent `p < proofs.size` (such as
`PUBLISH` or `KNOWN`), its support equals the support of its parent. -/
theorem supportAux_push_single_parent (proofs : Array ProofRow) (row : ProofRow) (p : Nat)
    (hp : p < proofs.size) (hpar : row.parents = [p]) (hng : row.rule.isGrant = false) :
    supportAux (proofs.push row) proofs.size = supportAux proofs p := by
  rw [supportAux.eq_def]
  dsimp only
  simp only [Array.getElem?_push_size, hpar, hng, Bool.false_eq_true, ↓reduceIte,
    List.foldl_cons, List.foldl_nil, hp, ↓reduceDIte, mergeSorted]
  exact supportAux_push_lt proofs row p hp

/-! ## 4. The eight live inference rules and `LiveGuestViews.Machine` -/

def appendProof (s : Store) (row : ProofRow) : Store × Nat :=
  ({ s with proofs := s.proofs.push row }, s.proofs.size)

/-- Execute one live Megalodon natural-deduction inference on the shared store. -/
def issue (s : Store) : Op → List Slot → Result (Store × Nat)
  | .hyp, [⟨.context, ctxId⟩, ⟨.number, idx⟩] =>
      match s.contexts[ctxId]? with
      | none => .error .refused
      | some ctx =>
          match ctx.hypotheses[idx]? with
          | none => .error .refused
          | some prop => .ok (appendProof s ⟨.hyp idx, ctx, prop, prop, []⟩)
  | .known, [⟨.context, ctxId⟩, ⟨.proof, namedId⟩] =>
      match s.contexts[ctxId]?, s.proofs[namedId]? with
      | some ctx, some row =>
          match row.rule.publishedName? with
          | none => .error .refused
          | some name =>
              if s.lookupNamedProof name = some namedId then
                match s.env.lookupKnown? name with
                | none => .error .refused
                | some source =>
                    match checkNorm s.env s.fuel source with
                    | .ok norm => .ok (appendProof s ⟨.known name, ctx, norm, source, [namedId]⟩)
                    | .error e => .error e
              else .error .refused
      | _, _ => .error .refused
  | .termApp, [⟨.context, ctxId⟩, ⟨.proof, pId⟩, ⟨.term, argId⟩] =>
      match s.contexts[ctxId]?, s.proofs[pId]?, s.terms[argId]? with
      | some ctx, some prow, some arg =>
          if prow.context = ctx then
            match prow.proposition with
            | .all dom body =>
                if inferTerm s.env ctx.typeDepth ctx.terms arg = some dom then
                  match checkDeltaNorm s.env s.fuel arg with
                  | .error e => .error e
                  | .ok argNorm =>
                      match checkNorm s.env s.fuel (Tm.instantiate argNorm body) with
                      | .error e => .error e
                      | .ok concl => .ok (appendProof s ⟨.termApp argId, ctx, concl, concl, [pId]⟩)
                else .error .refused
            | _ => .error .refused
          else .error .refused
      | _, _, _ => .error .refused
  | .proofApp, [⟨.context, ctxId⟩, ⟨.proof, pId⟩, ⟨.proof, qId⟩] =>
      match s.contexts[ctxId]?, s.proofs[pId]?, s.proofs[qId]? with
      | some ctx, some prow, some qrow =>
          if prow.context = ctx ∧ qrow.context = ctx then
            match prow.proposition with
            | .imp dom cod =>
                if qrow.proposition = dom then
                  .ok (appendProof s ⟨.proofApp, ctx, cod, cod, [pId, qId]⟩)
                else .error .refused
            | _ => .error .refused
          else .error .refused
      | _, _, _ => .error .refused
  | .termLam, [⟨.context, ctxId⟩, ⟨.type, tpId⟩, ⟨.proof, bodyId⟩] =>
      match s.contexts[ctxId]?, s.types[tpId]?, s.proofs[bodyId]? with
      | some ctx, some tp, some brow =>
          if tp.plainWellFormed ctx.typeDepth = true ∧ brow.context = ctx.termBinder tp then
            let concl := .all tp brow.proposition
            .ok (appendProof s ⟨.termLam tpId, ctx, concl, concl, [bodyId]⟩)
          else .error .refused
      | _, _, _ => .error .refused
  | .proofLam, [⟨.context, ctxId⟩, ⟨.term, srcId⟩, ⟨.proof, bodyId⟩] =>
      match s.contexts[ctxId]?, s.terms[srcId]?, s.proofs[bodyId]? with
      | some ctx, some src, some brow =>
          if inferTerm s.env ctx.typeDepth ctx.terms src = some .prop then
            match checkNorm s.env s.fuel src with
            | .error e => .error e
            | .ok norm =>
                if brow.context = ctx.proofBinder norm then
                  let concl := .imp norm brow.proposition
                  .ok (appendProof s ⟨.proofLam srcId, ctx, concl, concl, [bodyId]⟩)
                else .error .refused
          else .error .refused
      | _, _, _ => .error .refused
  | .typeApp, [⟨.context, ctxId⟩, ⟨.proof, pId⟩, ⟨.type, tpId⟩] =>
      match s.contexts[ctxId]?, s.proofs[pId]?, s.types[tpId]? with
      | some ctx, some prow, some tp =>
          if prow.context = ctx ∧ tp.plainWellFormed ctx.typeDepth = true then
            match prow.proposition with
            | .typeAll body =>
                let concl := Tm.typeInstantiate tp body
                .ok (appendProof s ⟨.typeApp tpId, ctx, concl, concl, [pId]⟩)
            | _ => .error .refused
          else .error .refused
      | _, _, _ => .error .refused
  | .typeLam, [⟨.context, ctxId⟩, ⟨.proof, bodyId⟩] =>
      match s.contexts[ctxId]?, s.proofs[bodyId]? with
      | some ctx, some brow =>
          if ctx.terms = [] ∧ ctx.hypotheses = [] ∧ brow.context = ctx.typeBinder then
            let concl := .typeAll brow.proposition
            .ok (appendProof s ⟨.typeLam, ctx, concl, concl, [bodyId]⟩)
          else .error .refused
      | _, _ => .error .refused
  | _, _ => .error .refused

/-- The `LiveGuestViews.Machine` instance for Megalodon / HOTG. -/
def machine : Machine Store Op := ⟨signature, issue⟩

/-- DAG, flat registers, and frame stacks agree identically on every Megalodon / HOTG call. -/
theorem view_triangle (s : Store) (v : View) (op : Op) (vs : List Slot) :
    LiveGuestViews.invoke machine s v op vs = LiveGuestViews.direct machine s op vs :=
  LiveGuestViews.triangle machine s v op vs

/-- Arbitrary interleavings of DAG, flat, and frame calls produce the exact same
handle/failure stream and final store as DAG-only execution. -/
theorem view_interleaving (s : Store) (cs : List (Call Op)) :
    LiveGuestViews.observe machine s cs =
      LiveGuestViews.observe machine s (cs.map fun c => { c with view := .dag }) :=
  LiveGuestViews.interleaving machine s cs

/-! ## 5. Manifest admission, live `DEFINE`, `PUBLISH`, and `CHECK` -/

/-- Admit one manifest item into the resident store, preserving the exact
distinction between logical refusal (`.refused`) and fuel exhaustion (`.incomplete`). -/
def Store.admitItem (s : Store) : Item → Result Store
  | .parameter name tp =>
      if s.env.lookupTerm? name = none ∧ tp.polyWellFormed 0 = true ∧
          (name, tp) ∈ s.authority.parameters then
        .ok { s with env := addTerm s.env ⟨name, tp, none⟩ }
      else .error .refused
  | .definition name tp body =>
      if s.env.lookupTerm? name = none ∧ tp.polyWellFormed 0 = true ∧
          Tm.normalizeOne body = (body, true) ∧ inferTerm s.env 0 [] body = some tp then
        .ok { s with env := addTerm s.env ⟨name, tp, some body⟩ }
      else .error .refused
  | .known name prop =>
      if s.env.lookupKnown? name = none ∧ checkProposition s.env 0 [] prop = true ∧
          ⟨name, prop⟩ ∈ s.authority.known then
        match checkNorm s.env s.fuel prop with
        | .error e => .error e
        | .ok norm =>
            let env' := addKnown s.env name prop
            let row : ProofRow := ⟨.grant name, emptyCtx, norm, prop, []⟩
            let id := s.proofs.size
            .ok { s with
              env := env'
              proofs := s.proofs.push row
              namedProofs := (name, id) :: s.namedProofs }
      else .error .refused
  | .theorem_ name prop pf =>
      if s.env.lookupKnown? name = none ∧ checkProposition s.env 0 [] prop = true then
        match checkNorm s.env s.fuel prop with
        | .error e => .error e
        | .ok norm =>
            if inferProof s.env s.fuel 0 [] [] pf = some norm then
              let env' := addKnown s.env name prop
              let row : ProofRow := ⟨.publish name, emptyCtx, norm, prop, []⟩
              let id := s.proofs.size
              .ok { s with
                env := env'
                proofs := s.proofs.push row
                namedProofs := (name, id) :: s.namedProofs }
            else .error .refused
      else .error .refused
  | .conjecture prop =>
      if checkProposition s.env 0 [] prop then .ok s else .error .refused

def Store.admitAll (s : Store) : List Item → Result Store
  | [] => .ok s
  | item :: rest =>
      match s.admitItem item with
      | .error e => .error e
      | .ok next => next.admitAll rest

/-- Open a resident store from a pinned authenticated HOTG manifest. -/
def loadManifest (m : HOTGManifest) (profile : Profile) (items : List Item) (fuel : Nat) :
    Result Store :=
  if m.authority.profile = profile ∧ m.imports = items then
    (Store.empty m.authority m.initial fuel).admitAll items
  else
    .error .refused

/-- Interactive `DEFINE name srcId`: checks local-name guard (not a 64-hex content
hash), freshness, typing, normalization, and installs a conservative definition. -/
def Store.defineTerm (s : Store) (name : Name) (srcId : Nat) : Result (Store × Nat) :=
  if isContentHash name = false ∧ s.env.lookupTerm? name = none ∧ s.env.lookupKnown? name = none then
    match s.terms[srcId]? with
    | none => .error .refused
    | some src =>
        match inferTerm s.env 0 [] src with
        | none => .error .refused
        | some tp =>
            if tp.polyWellFormed 0 = true then
              match checkNorm s.env s.fuel src with
              | .error e => .error e
              | .ok norm =>
                  if Tm.normalizeOne norm = (norm, true) ∧ inferTerm s.env 0 [] norm = some tp then
                    let s' := { s with env := addTerm s.env ⟨name, tp, some norm⟩ }
                    .ok (s'.internTerm (.named name))
                  else .error .refused
            else .error .refused
  else .error .refused

/-- Interactive `PUBLISH name claimId proofId`: verifies that `proofId` is a closed
proof handle convertible to the well-formed proposition `claimId`, registers
`name` as a known theorem, and issues a **distinct** proof occurrence handle
citing `[proofId]`. -/
def Store.publishTheorem (s : Store) (name : Name) (claimId proofId : Nat) :
    Result (Store × Nat) :=
  if isContentHash name = false ∧ s.env.lookupTerm? name = none ∧ s.env.lookupKnown? name = none then
    match s.terms[claimId]?, s.proofs[proofId]? with
    | some claim, some prow =>
        if prow.context = emptyCtx ∧ checkProposition s.env 0 [] claim = true then
          match checkNorm s.env s.fuel claim with
          | .error e => .error e
          | .ok normClaim =>
              if normClaim = prow.proposition then
                let id := s.proofs.size
                let row : ProofRow := ⟨.publish name, emptyCtx, normClaim, claim, [proofId]⟩
                let next : Store :=
                  { s with
                    env := addKnown s.env name claim
                    proofs := s.proofs.push row
                    namedProofs := (name, id) :: s.namedProofs }
                .ok (next, id)
              else .error .refused
        else .error .refused
    | _, _ => .error .refused
  else .error .refused

/-- Interactive `CHECK proofId ctxId claimId`: checks that proof handle `proofId`
proves a proposition convertible to `claimId` in context `ctxId`, separating
fuel exhaustion (`.incomplete`) from mismatch or ill-formedness (`.refused`). -/
def Store.checkHandle (s : Store) (proofId ctxId claimId : Nat) : Result Unit :=
  match s.proofs[proofId]?, s.contexts[ctxId]?, s.terms[claimId]? with
  | some prow, some ctx, some claim =>
      if prow.context = ctx ∧ checkProposition s.env ctx.typeDepth ctx.terms claim = true then
        match checkNorm s.env s.fuel claim with
        | .error e => .error e
        | .ok normClaim =>
            if normClaim = prow.proposition then .ok () else .error .refused
      else .error .refused
  | _, _, _ => .error .refused

/-! ## 6. Soundness invariant and preservation across all store operations -/

/-- A proof row is sound in `env` when its context hypotheses are supported in
`env` and it has an explicit finite-fuel `ProofJudgment.Proves` derivation
supported in `env`. -/
def RowSound (env : Environment) (row : ProofRow) : Prop :=
  ContextSupported (envSupport env) row.context.hypotheses ∧
  ∃ f pf, proofSupport pf ⊆ envSupport env ∧ Proves env f row.context pf row.proposition

/-- Monotonicity of `Proves` in normalization fuel. -/
theorem proves_mono {env : Environment} {f₁ f₂ : Nat} {ctx : Context} {pf : Pf} {prop : Tm}
    (hle : f₁ ≤ f₂) (h : Proves env f₁ ctx pf prop) : Proves env f₂ ctx pf prop := by
  induction h with
  | hyp found => exact .hyp found
  | known found norm => exact .known found (normalize_mono env _ _ hle norm)
  | termApp _ hty hdelta hnorm ih =>
      exact .termApp ih hty (BudgetIndependent.delta_mono env _ _ hle hdelta)
        (normalize_mono env _ _ hle hnorm)
  | proofApp _ _ ihf iha => exact .proofApp ihf iha
  | termLam hwf _ ih => exact .termLam hwf ih
  | proofLam hty hnorm _ ih => exact .proofLam hty (normalize_mono env _ _ hle hnorm) ih
  | typeApp _ ih => exact .typeApp ih
  | typeLam ht hh _ ih => exact .typeLam ht hh ih

/-- Soundness of a proof row transports along any monotonic extension of a
well-declared environment. -/
theorem RowSound.transport {s t : Environment} (hwd : EnvWellDeclared s)
    (hext : EnvExtends s t) {row : ProofRow} (hs : RowSound s row) : RowSound t row := by
  obtain ⟨hctx, f, pf, hpf, hprov⟩ := hs
  have hsub := hext.envSupport_subset
  refine ⟨fun p hp => (hctx p hp).trans hsub, f, pf, hpf.trans hsub, ?_⟩
  rw [← infer_iff] at hprov ⊢
  rw [hext.inferProof_eq hwd hctx hpf]
  exact hprov

/-- Validity invariant for a live Megalodon / HOTG store. -/
structure Store.Valid (s : Store) : Prop where
  wellDeclared : EnvWellDeclared s.env
  contextsSupported : ∀ (i : Nat) (ctx : Context), s.contexts[i]? = some ctx →
    ContextSupported (envSupport s.env) ctx.hypotheses
  parentsLt : ∀ (i : Nat) (row : ProofRow), s.proofs[i]? = some row → ∀ p ∈ row.parents, p < i
  namedValid : ∀ (name : Name) (h : Nat), s.lookupNamedProof name = some h →
    ∃ row, s.proofs[h]? = some row ∧ row.rule.publishedName? = some name ∧
      s.env.lookupKnown? name = some row.displayProp
  rowsSound : ∀ (i : Nat) (row : ProofRow), s.proofs[i]? = some row → RowSound s.env row

theorem Store.Valid.of_initial {auth : Authority} {initial : Environment} {fuel : Nat}
    (hinit : EnvWellDeclared initial) : (Store.empty auth initial fuel).Valid where
  wellDeclared := hinit
  contextsSupported i ctx h := by
    cases i with
    | zero =>
        simp only [Store.empty, List.getElem?_toArray, List.getElem?_cons_zero,
          Option.some.injEq] at h
        subst h
        exact contextSupported_nil _
    | succ _ => simp [Store.empty] at h
  parentsLt _ _ h := by simp [Store.empty] at h
  namedValid _ _ h := by simp [Store.empty, Store.lookupNamedProof, lookupNamedProofList] at h
  rowsSound _ _ h := by simp [Store.empty] at h

theorem Store.Valid.egalEmpty {auth : Authority} {fuel : Nat} :
    (Store.empty auth egalInitialEnv fuel).Valid :=
  Store.Valid.of_initial envWellDeclared_egalInitial

theorem Store.Valid.internType {s : Store} (hv : s.Valid) (tp : Tp) :
    (s.internType tp).1.Valid :=
  ⟨hv.wellDeclared, hv.contextsSupported, hv.parentsLt, hv.namedValid, hv.rowsSound⟩

theorem Store.Valid.internTerm {s : Store} (hv : s.Valid) (tm : Tm) :
    (s.internTerm tm).1.Valid :=
  ⟨hv.wellDeclared, hv.contextsSupported, hv.parentsLt, hv.namedValid, hv.rowsSound⟩

theorem Store.Valid.internContext {s : Store} (hv : s.Valid) {ctx : Context}
    (hctx : ContextSupported (envSupport s.env) ctx.hypotheses) :
    (s.internContext ctx).1.Valid where
  wellDeclared := hv.wellDeclared
  contextsSupported i c hc := by
    unfold Store.internContext internArray at hc
    dsimp only at hc
    cases hfind : findIdxAux s.contexts ctx s.contexts.size with
    | some _ =>
        rw [hfind] at hc
        exact hv.contextsSupported i c hc
    | none =>
        rw [hfind] at hc
        by_cases hlt : i < s.contexts.size
        · rw [array_getElem?_push_lt_eq s.contexts ctx hlt] at hc
          exact hv.contextsSupported i c hc
        · by_cases heq : i = s.contexts.size
          · subst heq
            rw [Array.getElem?_push_size] at hc
            cases Option.some.inj hc
            exact hctx
          · have hnone : (s.contexts.push ctx)[i]? = none :=
              Array.getElem?_eq_none (by simp; omega)
            rw [hnone] at hc
            cases hc
  parentsLt := hv.parentsLt
  namedValid := hv.namedValid
  rowsSound := hv.rowsSound

theorem Store.Valid.bindTerm {s s' : Store} {ctxId typeId outId : Nat}
    (hv : s.Valid) (hok : s.bindTerm ctxId typeId = .ok (s', outId)) : s'.Valid := by
  unfold Store.bindTerm at hok
  cases hc : s.contexts[ctxId]? <;> cases ht : s.types[typeId]? <;> simp [hc, ht] at hok
  rename_i ctx tp
  by_cases hwf : tp.plainWellFormed ctx.typeDepth = true
  · simp only [hwf, ↓reduceIte, Except.ok.injEq] at hok
    rcases hok with ⟨rfl, _⟩
    exact hv.internContext ((hv.contextsSupported ctxId ctx hc).shift 0 1)
  · simp [hwf] at hok

theorem Store.Valid.bindType {s s' : Store} {ctxId outId : Nat}
    (hv : s.Valid) (hok : s.bindType ctxId = .ok (s', outId)) : s'.Valid := by
  unfold Store.bindType at hok
  cases hc : s.contexts[ctxId]? with
  | none => simp [hc] at hok
  | some ctx =>
      simp only [hc] at hok
      by_cases hempty : (ctx.terms.isEmpty && ctx.hypotheses.isEmpty) = true
      · simp only [hempty, ↓reduceIte, Except.ok.injEq] at hok
        rcases hok with ⟨rfl, _⟩
        exact hv.internContext (contextSupported_nil _)
      · simp [hempty] at hok

theorem Store.Valid.assumeProp {s s' : Store} {ctxId termId outId : Nat}
    (hv : s.Valid) (hok : s.assumeProp ctxId termId = .ok (s', outId)) : s'.Valid := by
  unfold Store.assumeProp at hok
  cases hc : s.contexts[ctxId]? <;> cases ht : s.terms[termId]? <;> simp [hc, ht] at hok
  rename_i ctx tm
  by_cases hty : inferTerm s.env ctx.typeDepth ctx.terms tm = some .prop
  · simp only [hty, ↓reduceIte] at hok
    cases hnorm : checkNorm s.env s.fuel tm with
    | error e => simp [hnorm] at hok
    | ok norm =>
        simp only [hnorm, Except.ok.injEq] at hok
        rcases hok with ⟨rfl, _⟩
        have htmSupp := termSupport_subset_envSupport_of_inferTerm hty
        have hnormSupp := normalize_support hv.wellDeclared htmSupp
          ((checkNorm_ok_iff _ _ _ _).mp hnorm)
        exact hv.internContext ((hv.contextsSupported ctxId ctx hc).cons hnormSupp)
  · simp [hty] at hok

private theorem valid_appendProof {s : Store} (hv : s.Valid) (row : ProofRow)
    (hpar : ∀ p ∈ row.parents, p < s.proofs.size)
    (hsound : RowSound s.env row) : (appendProof s row).1.Valid where
  wellDeclared := hv.wellDeclared
  contextsSupported := hv.contextsSupported
  parentsLt i r hr := by
    by_cases hlt : i < s.proofs.size
    · simp only [appendProof, array_getElem?_push_lt_eq s.proofs row hlt] at hr
      exact hv.parentsLt i r hr
    · by_cases heq : i = s.proofs.size
      · subst heq
        simp only [appendProof, Array.getElem?_push_size, Option.some.injEq] at hr
        subst hr
        exact hpar
      · have hnone : (s.proofs.push row)[i]? = none := Array.getElem?_eq_none (by simp; omega)
        simp only [appendProof, hnone] at hr
        cases hr
  namedValid name h hn := by
    obtain ⟨r, hr, hpn, hlk⟩ := hv.namedValid name h hn
    have hlt : h < s.proofs.size := (Array.getElem?_eq_some_iff.mp hr).1
    exact ⟨r, by simp [appendProof, array_getElem?_push_lt_eq s.proofs row hlt, hr], hpn, hlk⟩
  rowsSound i r hr := by
    by_cases hlt : i < s.proofs.size
    · simp only [appendProof, array_getElem?_push_lt_eq s.proofs row hlt] at hr
      exact hv.rowsSound i r hr
    · by_cases heq : i = s.proofs.size
      · subst heq
        simp only [appendProof, Array.getElem?_push_size, Option.some.injEq] at hr
        subst hr
        exact hsound
      · have hnone : (s.proofs.push row)[i]? = none := Array.getElem?_eq_none (by simp; omega)
        simp only [appendProof, hnone] at hr
        cases hr

/-- Every accepted inference step of `issue` preserves `Store.Valid` and leaves
the environment unchanged. -/
theorem issue_valid {s s' : Store} {op : Op} {slots : List Slot} {id : Nat}
    (hv : s.Valid) (hok : issue s op slots = .ok (s', id)) :
    s'.Valid ∧ s'.env = s.env ∧ id = s.proofs.size := by
  cases op with
  | hyp =>
      rcases slots with _ | ⟨⟨ka, ctxId⟩, rest⟩; · cases hok
      cases ka <;> try cases hok
      rcases rest with _ | ⟨⟨kb, idx⟩, rest2⟩; · cases hok
      cases kb <;> try cases hok
      rcases rest2 with _ | _; ·
        dsimp only [issue] at hok
        cases hc : s.contexts[ctxId]? <;> simp only [hc] at hok
        · cases hok
        · rename_i ctx
          cases hh : ctx.hypotheses[idx]? <;> simp only [hh] at hok
          · cases hok
          · rename_i prop
            cases hok
            exact ⟨valid_appendProof hv _ (by simp)
              ⟨hv.contextsSupported ctxId ctx hc, 0, .hyp idx, Finset.empty_subset _, .hyp hh⟩,
              rfl, rfl⟩
      · cases hok
  | known =>
      rcases slots with _ | ⟨⟨ka, ctxId⟩, rest⟩; · cases hok
      cases ka <;> try cases hok
      rcases rest with _ | ⟨⟨kb, namedId⟩, rest2⟩; · cases hok
      cases kb <;> try cases hok
      rcases rest2 with _ | _; ·
        dsimp only [issue] at hok
        cases hc : s.contexts[ctxId]? <;> cases hp : s.proofs[namedId]? <;>
          simp only [hc, hp] at hok <;> try cases hok
        rename_i ctx row
        cases hpn : row.rule.publishedName? <;> simp only [hpn] at hok
        · cases hok
        · rename_i name
          by_cases hreg : s.lookupNamedProof name = some namedId
          · simp only [hreg, ↓reduceIte] at hok
            cases hlk : s.env.lookupKnown? name <;> simp only [hlk] at hok
            · cases hok
            · rename_i src
              cases hnorm : checkNorm s.env s.fuel src <;> simp only [hnorm] at hok
              · cases hok
              · rename_i norm
                cases hok
                have hlt : namedId < s.proofs.size := (Array.getElem?_eq_some_iff.mp hp).1
                refine ⟨valid_appendProof hv _ (by simpa using hlt) ?_, rfl, rfl⟩
                refine ⟨hv.contextsSupported ctxId ctx hc, s.fuel, .known name, ?_,
                  .known hlk ((checkNorm_ok_iff _ _ _ _).mp hnorm)⟩
                simpa [proofSupport, mem_envSupport_knownName] using
                  (show (s.env.lookupKnown? name).isSome by simp [hlk])
          · simp only [hreg, ↓reduceIte] at hok; cases hok
      · cases hok
  | termApp =>
      rcases slots with _ | ⟨⟨ka, ctxId⟩, rest⟩; · cases hok
      cases ka <;> try cases hok
      rcases rest with _ | ⟨⟨kb, pId⟩, rest2⟩; · cases hok
      cases kb <;> try cases hok
      rcases rest2 with _ | ⟨⟨kc, argId⟩, rest3⟩; · cases hok
      cases kc <;> try cases hok
      rcases rest3 with _ | _; ·
        dsimp only [issue] at hok
        cases hc : s.contexts[ctxId]? <;> cases hp : s.proofs[pId]? <;>
          cases ha : s.terms[argId]? <;> simp only [hc, hp, ha] at hok <;> try cases hok
        rename_i ctx prow arg
        by_cases hceq : prow.context = ctx
        · simp only [hceq, ↓reduceIte] at hok
          cases hprop : prow.proposition <;> simp only [hprop] at hok <;> try cases hok
          rename_i dom body
          by_cases hty : inferTerm s.env ctx.typeDepth ctx.terms arg = some dom
          · simp only [hty, ↓reduceIte] at hok
            cases hd : checkDeltaNorm s.env s.fuel arg <;> simp only [hd] at hok
            · cases hok
            · rename_i argNorm
              cases hn : checkNorm s.env s.fuel (Tm.instantiate argNorm body) <;>
                simp only [hn] at hok
              · cases hok
              · rename_i concl
                cases hok
                have hlt : pId < s.proofs.size := (Array.getElem?_eq_some_iff.mp hp).1
                obtain ⟨_, fp, pf, hpf, hprov⟩ := hv.rowsSound pId prow hp
                rw [hceq, hprop] at hprov
                refine ⟨valid_appendProof hv _ (by simpa using hlt) ?_, rfl, rfl⟩
                exact ⟨hv.contextsSupported ctxId ctx hc, max fp s.fuel, .termApp pf arg,
                  Finset.union_subset hpf (termSupport_subset_envSupport_of_inferTerm hty),
                  .termApp (proves_mono (Nat.le_max_left _ _) hprov) hty
                    (BudgetIndependent.delta_mono _ _ _ (Nat.le_max_right _ _)
                      ((checkDeltaNorm_ok_iff _ _ _ _).mp hd))
                    (normalize_mono _ _ _ (Nat.le_max_right _ _)
                      ((checkNorm_ok_iff _ _ _ _).mp hn))⟩
          · simp only [hty, ↓reduceIte] at hok; cases hok
        · simp only [hceq, ↓reduceIte] at hok; cases hok
      · cases hok
  | proofApp =>
      rcases slots with _ | ⟨⟨ka, ctxId⟩, rest⟩; · cases hok
      cases ka <;> try cases hok
      rcases rest with _ | ⟨⟨kb, pId⟩, rest2⟩; · cases hok
      cases kb <;> try cases hok
      rcases rest2 with _ | ⟨⟨kc, qId⟩, rest3⟩; · cases hok
      cases kc <;> try cases hok
      rcases rest3 with _ | _; ·
        dsimp only [issue] at hok
        cases hc : s.contexts[ctxId]? <;> cases hp : s.proofs[pId]? <;>
          cases hq : s.proofs[qId]? <;> simp only [hc, hp, hq] at hok <;> try cases hok
        rename_i ctx prow qrow
        by_cases hceq : prow.context = ctx ∧ qrow.context = ctx
        · simp only [hceq, and_self, ↓reduceIte] at hok
          cases hprop : prow.proposition <;> simp only [hprop] at hok <;> try cases hok
          rename_i dom cod
          by_cases hqeq : qrow.proposition = dom
          · simp only [hqeq, ↓reduceIte] at hok
            cases hok
            have hltp : pId < s.proofs.size := (Array.getElem?_eq_some_iff.mp hp).1
            have hltq : qId < s.proofs.size := (Array.getElem?_eq_some_iff.mp hq).1
            obtain ⟨_, fp, pfp, hpfp, hprovp⟩ := hv.rowsSound pId prow hp
            obtain ⟨_, fq, pfq, hpfq, hprovq⟩ := hv.rowsSound qId qrow hq
            rw [hceq.1, hprop] at hprovp
            rw [hceq.2, hqeq] at hprovq
            refine ⟨valid_appendProof hv _
              (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
                  · exact hltp
                  · rcases List.mem_singleton.mp hx' with rfl; exact hltq) ?_, rfl, rfl⟩
            exact ⟨hv.contextsSupported ctxId ctx hc, max fp fq, .proofApp pfp pfq,
              Finset.union_subset hpfp hpfq,
              .proofApp (proves_mono (Nat.le_max_left _ _) hprovp)
                (proves_mono (Nat.le_max_right _ _) hprovq)⟩
          · simp only [hqeq, ↓reduceIte] at hok; cases hok
        · simp only [hceq, ↓reduceIte] at hok; cases hok
      · cases hok
  | termLam =>
      rcases slots with _ | ⟨⟨ka, ctxId⟩, rest⟩; · cases hok
      cases ka <;> try cases hok
      rcases rest with _ | ⟨⟨kb, tpId⟩, rest2⟩; · cases hok
      cases kb <;> try cases hok
      rcases rest2 with _ | ⟨⟨kc, bodyId⟩, rest3⟩; · cases hok
      cases kc <;> try cases hok
      rcases rest3 with _ | _; ·
        dsimp only [issue] at hok
        cases hc : s.contexts[ctxId]? <;> cases ht : s.types[tpId]? <;>
          cases hb : s.proofs[bodyId]? <;> simp only [hc, ht, hb] at hok <;> try cases hok
        rename_i ctx tp brow
        by_cases hcond : tp.plainWellFormed ctx.typeDepth = true ∧ brow.context = ctx.termBinder tp
        · simp only [hcond, and_self, ↓reduceIte] at hok
          cases hok
          have hlt : bodyId < s.proofs.size := (Array.getElem?_eq_some_iff.mp hb).1
          obtain ⟨_, fb, pfb, hpfb, hprovb⟩ := hv.rowsSound bodyId brow hb
          rw [hcond.2] at hprovb
          exact ⟨valid_appendProof hv _ (by simpa using hlt)
            ⟨hv.contextsSupported ctxId ctx hc, fb, .termLam tp pfb, hpfb,
              .termLam hcond.1 hprovb⟩, rfl, rfl⟩
        · simp only [hcond, ↓reduceIte] at hok; cases hok
      · cases hok
  | proofLam =>
      rcases slots with _ | ⟨⟨ka, ctxId⟩, rest⟩; · cases hok
      cases ka <;> try cases hok
      rcases rest with _ | ⟨⟨kb, srcId⟩, rest2⟩; · cases hok
      cases kb <;> try cases hok
      rcases rest2 with _ | ⟨⟨kc, bodyId⟩, rest3⟩; · cases hok
      cases kc <;> try cases hok
      rcases rest3 with _ | _; ·
        dsimp only [issue] at hok
        cases hc : s.contexts[ctxId]? <;> cases hs : s.terms[srcId]? <;>
          cases hb : s.proofs[bodyId]? <;> simp only [hc, hs, hb] at hok <;> try cases hok
        rename_i ctx src brow
        by_cases hty : inferTerm s.env ctx.typeDepth ctx.terms src = some .prop
        · simp only [hty, ↓reduceIte] at hok
          cases hn : checkNorm s.env s.fuel src <;> simp only [hn] at hok
          · cases hok
          · rename_i norm
            by_cases hbc : brow.context = ctx.proofBinder norm
            · simp only [hbc, ↓reduceIte] at hok
              cases hok
              have hlt : bodyId < s.proofs.size := (Array.getElem?_eq_some_iff.mp hb).1
              obtain ⟨_, fb, pfb, hpfb, hprovb⟩ := hv.rowsSound bodyId brow hb
              rw [hbc] at hprovb
              refine ⟨valid_appendProof hv _ (by simpa using hlt) ?_, rfl, rfl⟩
              exact ⟨hv.contextsSupported ctxId ctx hc, max fb s.fuel, .proofLam src pfb,
                Finset.union_subset (termSupport_subset_envSupport_of_inferTerm hty) hpfb,
                .proofLam hty (normalize_mono _ _ _ (Nat.le_max_right _ _)
                  ((checkNorm_ok_iff _ _ _ _).mp hn))
                  (proves_mono (Nat.le_max_left _ _) hprovb)⟩
            · simp only [hbc, ↓reduceIte] at hok; cases hok
        · simp only [hty, ↓reduceIte] at hok; cases hok
      · cases hok
  | typeApp =>
      rcases slots with _ | ⟨⟨ka, ctxId⟩, rest⟩; · cases hok
      cases ka <;> try cases hok
      rcases rest with _ | ⟨⟨kb, pId⟩, rest2⟩; · cases hok
      cases kb <;> try cases hok
      rcases rest2 with _ | ⟨⟨kc, tpId⟩, rest3⟩; · cases hok
      cases kc <;> try cases hok
      rcases rest3 with _ | _; ·
        dsimp only [issue] at hok
        cases hc : s.contexts[ctxId]? <;> cases hp : s.proofs[pId]? <;>
          cases ht : s.types[tpId]? <;> simp only [hc, hp, ht] at hok <;> try cases hok
        rename_i ctx prow tp
        by_cases hcond : prow.context = ctx ∧ tp.plainWellFormed ctx.typeDepth = true
        · simp only [hcond, and_self, ↓reduceIte] at hok
          cases hprop : prow.proposition <;> simp only [hprop] at hok <;> cases hok
          rename_i body
          have hlt : pId < s.proofs.size := (Array.getElem?_eq_some_iff.mp hp).1
          obtain ⟨_, fp, pfp, hpfp, hprovp⟩ := hv.rowsSound pId prow hp
          rw [hcond.1, hprop] at hprovp
          exact ⟨valid_appendProof hv _ (by simpa using hlt)
            ⟨hv.contextsSupported ctxId ctx hc, fp, .typeApp pfp tp, hpfp, .typeApp hprovp⟩,
            rfl, rfl⟩
        · simp only [hcond, ↓reduceIte] at hok; cases hok
      · cases hok
  | typeLam =>
      rcases slots with _ | ⟨⟨ka, ctxId⟩, rest⟩; · cases hok
      cases ka <;> try cases hok
      rcases rest with _ | ⟨⟨kb, bodyId⟩, rest2⟩; · cases hok
      cases kb <;> try cases hok
      rcases rest2 with _ | _; ·
        dsimp only [issue] at hok
        cases hc : s.contexts[ctxId]? <;> cases hb : s.proofs[bodyId]? <;>
          simp only [hc, hb] at hok <;> try cases hok
        rename_i ctx brow
        by_cases hcond : ctx.terms = [] ∧ ctx.hypotheses = [] ∧ brow.context = ctx.typeBinder
        · simp only [hcond, and_self, ↓reduceIte] at hok
          cases hok
          have hlt : bodyId < s.proofs.size := (Array.getElem?_eq_some_iff.mp hb).1
          obtain ⟨_, fb, pfb, hpfb, hprovb⟩ := hv.rowsSound bodyId brow hb
          rw [hcond.2.2] at hprovb
          exact ⟨valid_appendProof hv _ (by simpa using hlt)
            ⟨hv.contextsSupported ctxId ctx hc, fb, .typeLam pfb, hpfb,
              .typeLam hcond.1 hcond.2.1 hprovb⟩, rfl, rfl⟩
        · simp only [hcond, ↓reduceIte] at hok; cases hok
      · cases hok

/-- `LiveGuestViews.invoke` preserves `Store.Valid` in every view (DAG, flat, frames). -/
theorem invoke_valid {s s' : Store} {v : View} {op : Op} {vs : List Slot} {id : Nat}
    (hv : s.Valid) (hok : LiveGuestViews.invoke machine s v op vs = .ok (s', id)) :
    s'.Valid ∧ s'.env = s.env ∧ id = s.proofs.size := by
  rw [view_triangle] at hok
  unfold LiveGuestViews.direct at hok
  split at hok
  · exact issue_valid hv hok
  · cases hok

/-- Arbitrary interleaved sequences of DAG/flat/frame calls preserve `Store.Valid`. -/
theorem observe_valid (s : Store) (cs : List (Call Op)) (hv : s.Valid) :
    (LiveGuestViews.observe machine s cs).2.Valid ∧
      (LiveGuestViews.observe machine s cs).2.env = s.env := by
  induction cs generalizing s with
  | nil => exact ⟨hv, rfl⟩
  | cons c cs ih =>
      simp only [LiveGuestViews.observe]
      cases hstep : LiveGuestViews.invoke machine s c.view c.op c.inputs with
      | error _ => exact ih s hv
      | ok res =>
          rcases res with ⟨next, id⟩
          obtain ⟨hv', henv, _⟩ := invoke_valid hv hstep
          obtain ⟨hvf, henvf⟩ := ih next hv'
          exact ⟨hvf, henvf.trans henv⟩

private theorem valid_extend_env {s : Store} (hv : s.Valid) {env' : Environment}
    (hwd' : EnvWellDeclared env') (hext : EnvExtends s.env env') :
    ({ s with env := env' } : Store).Valid where
  wellDeclared := hwd'
  contextsSupported i ctx hc :=
    fun p hp => (hv.contextsSupported i ctx hc p hp).trans hext.envSupport_subset
  parentsLt := hv.parentsLt
  namedValid name h hn := by
    obtain ⟨row, hr, hpn, hlk⟩ := hv.namedValid name h hn
    exact ⟨row, hr, hpn, hext.known name row.displayProp hlk⟩
  rowsSound i row hr := (hv.rowsSound i row hr).transport hv.wellDeclared hext

/-- Admitting one manifest item preserves `Store.Valid`, keeps `authority`/`fuel`
fixed, and corresponds to an actual `NativeAdmission.Admits` step. -/
theorem admitItem_valid {s s' : Store} {item : Item} (hv : s.Valid)
    (hok : s.admitItem item = .ok s') :
    s'.Valid ∧ s'.authority = s.authority ∧ s'.fuel = s.fuel ∧
      Admits s.authority s.fuel s.env item s'.env := by
  cases item with
  | parameter name tp =>
      simp only [Store.admitItem] at hok
      by_cases hc : s.env.lookupTerm? name = none ∧ tp.polyWellFormed 0 = true ∧
          (name, tp) ∈ s.authority.parameters
      · simp only [hc, and_self, ↓reduceIte, Except.ok.injEq] at hok
        subst hok
        have hadm : Admits s.authority s.fuel s.env (.parameter name tp)
            (addTerm s.env ⟨name, tp, none⟩) := .parameter hc.1 hc.2.1 hc.2.2
        exact ⟨valid_extend_env hv (hv.wellDeclared.of_admits hadm) (EnvExtends.of_admits hadm),
          rfl, rfl, hadm⟩
      · simp [hc] at hok
  | definition name tp body =>
      simp only [Store.admitItem] at hok
      by_cases hc : s.env.lookupTerm? name = none ∧ tp.polyWellFormed 0 = true ∧
          Tm.normalizeOne body = (body, true) ∧ inferTerm s.env 0 [] body = some tp
      · simp only [hc, and_self, ↓reduceIte, Except.ok.injEq] at hok
        subst hok
        have hadm : Admits s.authority s.fuel s.env (.definition name tp body)
            (addTerm s.env ⟨name, tp, some body⟩) := .definition hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
        exact ⟨valid_extend_env hv (hv.wellDeclared.of_admits hadm) (EnvExtends.of_admits hadm),
          rfl, rfl, hadm⟩
      · simp [hc] at hok
  | known name prop =>
      simp only [Store.admitItem] at hok
      by_cases hc : s.env.lookupKnown? name = none ∧
          checkProposition s.env 0 [] prop = true ∧ ⟨name, prop⟩ ∈ s.authority.known
      · simp only [hc, and_self, ↓reduceIte] at hok
        cases hnorm : checkNorm s.env s.fuel prop with
        | error e => simp [hnorm] at hok
        | ok norm =>
            simp only [hnorm, Except.ok.injEq] at hok
            subst hok
            have hadm : Admits s.authority s.fuel s.env (.known name prop)
                (addKnown s.env name prop) := .known hc.1 hc.2.1 hc.2.2
            have hext := EnvExtends.of_admits hadm
            have hwd' := hv.wellDeclared.of_admits hadm
            have hbase := valid_extend_env hv hwd' hext
            have hlookNew : (addKnown s.env name prop).lookupKnown? name = some prop := by
              simp [addKnown, Environment.lookupKnown?, lookupKnownList?]
            have hnormNew : MathdataKernel.normalize (addKnown s.env name prop) s.fuel prop =
                some norm := by
              rw [hext.normalize_eq hv.wellDeclared
                (termSupport_subset_envSupport_of_checkProposition hc.2.1)]
              exact (checkNorm_ok_iff _ _ _ _).mp hnorm
            have hrowSound : RowSound (addKnown s.env name prop)
                ⟨.grant name, emptyCtx, norm, prop, []⟩ := by
              refine ⟨contextSupported_nil _, s.fuel, .known name, ?_, .known hlookNew hnormNew⟩
              simpa [proofSupport, mem_envSupport_knownName] using
                (show ((addKnown s.env name prop).lookupKnown? name).isSome by simp [hlookNew])
            have happ := valid_appendProof hbase ⟨.grant name, emptyCtx, norm, prop, []⟩
              (by simp) hrowSound
            refine ⟨⟨happ.wellDeclared, happ.contextsSupported, happ.parentsLt, ?_, happ.rowsSound⟩,
              rfl, rfl, hadm⟩
            intro k h hk
            simp only [Store.lookupNamedProof, lookupNamedProofList] at hk
            by_cases hname : name = k
            · subst hname
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hk
              subst hk
              exact ⟨⟨.grant name, emptyCtx, norm, prop, []⟩, by simp, rfl, hlookNew⟩
            · simp only [beq_iff_eq, hname, ↓reduceIte] at hk
              exact happ.namedValid k h hk
      · simp [hc] at hok
  | theorem_ name prop pf =>
      simp only [Store.admitItem] at hok
      by_cases hc : s.env.lookupKnown? name = none ∧ checkProposition s.env 0 [] prop = true
      · simp only [hc, and_self, ↓reduceIte] at hok
        cases hnorm : checkNorm s.env s.fuel prop with
        | error e => simp [hnorm] at hok
        | ok norm =>
            simp only [hnorm] at hok
            by_cases hpf : inferProof s.env s.fuel 0 [] [] pf = some norm
            · simp only [hpf, ↓reduceIte, Except.ok.injEq] at hok
              subst hok
              have hchk : checkProof s.env s.fuel 0 [] [] pf prop = true := by
                simp [checkProof, checkNormalizedProof, (checkNorm_ok_iff _ _ _ _).mp hnorm, hpf]
              have hadm : Admits s.authority s.fuel s.env (.theorem_ name prop pf)
                  (addKnown s.env name prop) := .theorem_ hc.1 hc.2 hchk
              have hext := EnvExtends.of_admits hadm
              have hwd' := hv.wellDeclared.of_admits hadm
              have hbase := valid_extend_env hv hwd' hext
              have hlookNew : (addKnown s.env name prop).lookupKnown? name = some prop := by
                simp [addKnown, Environment.lookupKnown?, lookupKnownList?]
              have hnormNew : MathdataKernel.normalize (addKnown s.env name prop) s.fuel prop =
                  some norm := by
                rw [hext.normalize_eq hv.wellDeclared
                  (termSupport_subset_envSupport_of_checkProposition hc.2)]
                exact (checkNorm_ok_iff _ _ _ _).mp hnorm
              have hrowSound : RowSound (addKnown s.env name prop)
                  ⟨.publish name, emptyCtx, norm, prop, []⟩ := by
                refine ⟨contextSupported_nil _, s.fuel, .known name, ?_, .known hlookNew hnormNew⟩
                simpa [proofSupport, mem_envSupport_knownName] using
                  (show ((addKnown s.env name prop).lookupKnown? name).isSome by simp [hlookNew])
              have happ := valid_appendProof hbase ⟨.publish name, emptyCtx, norm, prop, []⟩
                (by simp) hrowSound
              refine ⟨⟨happ.wellDeclared, happ.contextsSupported, happ.parentsLt, ?_, happ.rowsSound⟩,
                rfl, rfl, hadm⟩
              intro k h hk
              simp only [Store.lookupNamedProof, lookupNamedProofList] at hk
              by_cases hname : name = k
              · subst hname
                simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hk
                subst hk
                exact ⟨⟨.publish name, emptyCtx, norm, prop, []⟩, by simp, rfl, hlookNew⟩
              · simp only [beq_iff_eq, hname, ↓reduceIte] at hk
                exact happ.namedValid k h hk
            · simp [hpf] at hok
      · simp [hc] at hok
  | conjecture prop =>
      simp only [Store.admitItem] at hok
      by_cases hprop : checkProposition s.env 0 [] prop = true
      · simp only [hprop, ↓reduceIte, Except.ok.injEq] at hok
        subst hok
        exact ⟨hv, rfl, rfl, .conjecture hprop⟩
      · simp [hprop] at hok

theorem admitAll_valid {s s' : Store} {items : List Item} (hv : s.Valid)
    (hok : s.admitAll items = .ok s') :
    s'.Valid ∧ AdmitsAll s.authority s.fuel s.env items s'.env := by
  induction items generalizing s with
  | nil =>
      cases Except.ok.inj hok
      exact ⟨hv, .nil _⟩
  | cons item rest ih =>
      unfold Store.admitAll at hok
      cases hstep : s.admitItem item with
      | error e => simp [hstep] at hok
      | ok mid =>
          simp only [hstep] at hok
          obtain ⟨hvm, hauth, hfuel, hadm⟩ := admitItem_valid hv hstep
          obtain ⟨hv', hall⟩ := ih hvm hok
          rw [hauth, hfuel] at hall
          exact ⟨hv', .cons hadm hall⟩

/-- Loading an authenticated HOTG manifest produces a valid resident store whose
environment is admitted by `NativeAdmission.AdmitsAll`. -/
theorem loadManifest_valid {m : HOTGManifest} {p : Profile} {items : List Item}
    {fuel : Nat} {s : Store} (hinit : EnvWellDeclared m.initial)
    (hok : loadManifest m p items fuel = .ok s) :
    m.authority.profile = p ∧ m.imports = items ∧
      AdmitsAll m.authority fuel m.initial items s.env ∧ s.Valid := by
  unfold loadManifest at hok
  by_cases hc : m.authority.profile = p ∧ m.imports = items
  · simp only [hc, and_self, ↓reduceIte] at hok
    obtain ⟨hvs, hall⟩ := admitAll_valid (Store.Valid.of_initial hinit) hok
    exact ⟨hc.1, hc.2, hall, hvs⟩
  · simp [hc] at hok

/-- Interactive `DEFINE` preserves `Store.Valid`, corresponds to a conservative
`NativeAdmission.Admits.definition`, and extends `s.env` monotonically. -/
theorem defineTerm_valid {s s' : Store} {name : Name} {srcId outId : Nat}
    (hv : s.Valid) (hok : s.defineTerm name srcId = .ok (s', outId)) :
    s'.Valid ∧ EnvExtends s.env s'.env ∧
      ∃ tp norm, Admits s.authority s.fuel s.env (.definition name tp norm) s'.env := by
  unfold Store.defineTerm at hok
  by_cases hguard : isContentHash name = false ∧ s.env.lookupTerm? name = none ∧
      s.env.lookupKnown? name = none
  · simp only [hguard, and_self, ↓reduceIte] at hok
    cases hs : s.terms[srcId]? <;> simp [hs] at hok
    rename_i src
    cases hty : inferTerm s.env 0 [] src <;> simp [hty] at hok
    rename_i tp
    by_cases hwf : tp.polyWellFormed 0 = true
    · simp only [hwf, ↓reduceIte] at hok
      cases hn : checkNorm s.env s.fuel src <;> simp [hn] at hok
      rename_i norm
      by_cases hchk : Tm.normalizeOne norm = (norm, true) ∧ inferTerm s.env 0 [] norm = some tp
      · simp only [hchk, and_self, ↓reduceIte, Except.ok.injEq] at hok
        rcases hok with ⟨rfl, _⟩
        have hadm : Admits s.authority s.fuel s.env (.definition name tp norm)
            (addTerm s.env ⟨name, tp, some norm⟩) :=
          .definition hguard.2.1 hwf hchk.1 hchk.2
        have hext := EnvExtends.of_admits hadm
        have hv1 := valid_extend_env hv (hv.wellDeclared.of_admits hadm) hext
        exact ⟨hv1.internTerm (.named name), hext, tp, norm, hadm⟩
      · simp [hchk] at hok
    · simp [hwf] at hok
  · simp [hguard] at hok

/-- Interactive `PUBLISH` preserves `Store.Valid`, issues a distinct handle
`id ≠ proofId` preserving exact chronological grant support `support s' id = support s proofId`,
and produces an actual `NativeAdmission.Admits.theorem_` derivation. -/
theorem publishTheorem_valid {s s' : Store} {name : Name} {claimId proofId id : Nat}
    (hv : s.Valid) (hok : s.publishTheorem name claimId proofId = .ok (s', id)) :
    s'.Valid ∧ EnvExtends s.env s'.env ∧ id = s.proofs.size ∧ id ≠ proofId ∧
      s'.support id = s.support proofId ∧
      ∃ fuel' pf claim, s.terms[claimId]? = some claim ∧
        Admits s.authority fuel' s.env (.theorem_ name claim pf) s'.env := by
  unfold Store.publishTheorem at hok
  by_cases hguard : isContentHash name = false ∧ s.env.lookupTerm? name = none ∧
      s.env.lookupKnown? name = none
  · simp only [hguard, and_self, ↓reduceIte] at hok
    cases hcl : s.terms[claimId]? <;> cases hp : s.proofs[proofId]? <;> simp [hcl, hp] at hok
    rename_i claim prow
    by_cases hcp : prow.context = emptyCtx ∧ checkProposition s.env 0 [] claim = true
    · simp only [hcp, and_self, ↓reduceIte] at hok
      cases hn : checkNorm s.env s.fuel claim <;> simp [hn] at hok
      rename_i normClaim
      by_cases heq : normClaim = prow.proposition
      · simp only [heq, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, rfl⟩
        have hlt : proofId < s.proofs.size := (Array.getElem?_eq_some_iff.mp hp).1
        obtain ⟨_, fp, pf, hpf, hprov⟩ := hv.rowsSound proofId prow hp
        rw [hcp.1, ← heq] at hprov
        let fuel' := max fp s.fuel
        have hnorm' : MathdataKernel.normalize s.env fuel' claim = some normClaim :=
          normalize_mono s.env claim normClaim (Nat.le_max_right fp s.fuel)
            ((checkNorm_ok_iff _ _ _ _).mp hn)
        have hprov' : inferProof s.env fuel' 0 [] [] pf = some normClaim :=
          (proves_mono (Nat.le_max_left fp s.fuel) hprov).infer
        have hchk : checkProof s.env fuel' 0 [] [] pf claim = true := by
          simp [checkProof, checkNormalizedProof, hnorm', hprov']
        have hadm : Admits s.authority fuel' s.env (.theorem_ name claim pf)
            (addKnown s.env name claim) := .theorem_ hguard.2.2 hcp.2 hchk
        have hext := EnvExtends.of_admits hadm
        have hwd' := hv.wellDeclared.of_admits hadm
        have hbase := valid_extend_env hv hwd' hext
        have hlookNew : (addKnown s.env name claim).lookupKnown? name = some claim := by
          simp [addKnown, Environment.lookupKnown?, lookupKnownList?]
        have hnormNew : MathdataKernel.normalize (addKnown s.env name claim) fuel'
            claim = some normClaim := by
          rw [hext.normalize_eq hv.wellDeclared
            (termSupport_subset_envSupport_of_checkProposition hcp.2)]
          exact hnorm'
        have hrowSound : RowSound (addKnown s.env name claim)
            ⟨.publish name, emptyCtx, normClaim, claim, [proofId]⟩ := by
          refine ⟨contextSupported_nil _, fuel', .known name, ?_, .known hlookNew hnormNew⟩
          simpa [proofSupport, mem_envSupport_knownName] using
            (show ((addKnown s.env name claim).lookupKnown? name).isSome by simp [hlookNew])
        have happ := valid_appendProof hbase
          ⟨.publish name, emptyCtx, normClaim, claim, [proofId]⟩
          (by simpa using hlt) hrowSound
        have hv' : ({ s with
            env := addKnown s.env name claim
            proofs := s.proofs.push ⟨.publish name, emptyCtx, normClaim, claim, [proofId]⟩
            namedProofs := (name, s.proofs.size) :: s.namedProofs } : Store).Valid := by
          refine ⟨happ.wellDeclared, happ.contextsSupported, happ.parentsLt, ?_, happ.rowsSound⟩
          intro k h hk
          simp only [Store.lookupNamedProof, lookupNamedProofList] at hk
          by_cases hname : name = k
          · subst hname
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hk
            subst hk
            exact ⟨⟨.publish name, emptyCtx, normClaim, claim, [proofId]⟩, by simp, rfl, hlookNew⟩
          · simp only [beq_iff_eq, hname, ↓reduceIte] at hk
            exact happ.namedValid k h hk
        have hsupp : supportAux
            (s.proofs.push ⟨.publish name, emptyCtx, normClaim, claim, [proofId]⟩)
            s.proofs.size = supportAux s.proofs proofId :=
          supportAux_push_single_parent s.proofs _ proofId hlt rfl rfl
        rw [← heq]
        exact ⟨hv', hext, rfl, Nat.ne_of_gt hlt, hsupp, fuel', pf, claim, rfl, hadm⟩
      · simp [heq] at hok
    · simp [hcp] at hok
  · simp [hguard] at hok

/-- Main soundness endpoint: every proof handle in any valid live store denotes
an independently accepted `MathdataKernel.inferProof` derivation at a finite
fuel bound in the store's current environment. -/
theorem handle_sound {s : Store} (hv : s.Valid) {id : Nat} {row : ProofRow}
    (hrow : s.proofs[id]? = some row) :
    ∃ fuel proof,
      inferProof s.env fuel row.context.typeDepth row.context.terms row.context.hypotheses proof =
        some row.proposition := by
  obtain ⟨_, f, pf, _, hprov⟩ := hv.rowsSound id row hrow
  exact ⟨f, pf, hprov.infer⟩

/-- Soundness of `checkHandle`: when `checkHandle` accepts a proof handle against
a source claim in context `ctx`, there is a finite fuel and proof term accepted
by `MathdataKernel.checkProof`. -/
theorem checkHandle_sound {s : Store} (hv : s.Valid) {proofId ctxId claimId : Nat}
    {ctx : Context} {claim : Tm}
    (hc : s.contexts[ctxId]? = some ctx)
    (hcl : s.terms[claimId]? = some claim)
    (hok : s.checkHandle proofId ctxId claimId = .ok ()) :
    checkProposition s.env ctx.typeDepth ctx.terms claim = true ∧
    ∃ fuel proof,
      checkProof s.env fuel ctx.typeDepth ctx.terms ctx.hypotheses proof claim = true := by
  unfold Store.checkHandle at hok
  cases hp : s.proofs[proofId]? <;> simp [hp, hc, hcl] at hok
  rename_i prow
  by_cases hcp : prow.context = ctx ∧ checkProposition s.env ctx.typeDepth ctx.terms claim = true
  · simp only [hcp, and_self, ↓reduceIte] at hok
    cases hn : checkNorm s.env s.fuel claim <;> simp [hn] at hok
    rename_i normClaim
    by_cases heq : normClaim = prow.proposition
    · obtain ⟨f, pf, hinf⟩ := handle_sound hv hp
      rw [hcp.1] at hinf
      refine ⟨hcp.2, max f s.fuel, pf, ?_⟩
      have hnorm' : MathdataKernel.normalize s.env (max f s.fuel) claim = some normClaim :=
        normalize_mono s.env claim normClaim (Nat.le_max_right f s.fuel)
          ((checkNorm_ok_iff _ _ _ _).mp hn)
      have hinf' : inferProof s.env (max f s.fuel) ctx.typeDepth ctx.terms
          ctx.hypotheses pf = some normClaim := by
        rw [heq]
        exact (proves_mono (Nat.le_max_left f s.fuel) (proves_of_infer hinf)).infer
      simp [checkProof, checkNormalizedProof, hnorm', hinf']
    · simp [heq] at hok
  · simp [hcp] at hok

/-! ## 7. Witnessed source-to-live completeness (explicit hypotheses, no blanket claim) -/

/-- Explicit hypotheses under which a source `Pf` can be replayed directly in a
live store: every referenced `known` name has a registered live proof handle,
and every `typeApp` argument is plain well-formed at its local type depth. -/
def ProofReplayable (s : Store) : Nat → Pf → Prop
  | _, .gpa _ => False
  | _, .hyp _ => True
  | _, .known name => ∃ h, s.lookupNamedProof name = some h
  | d, .termApp p _ => ProofReplayable s d p
  | d, .proofApp p q => ProofReplayable s d p ∧ ProofReplayable s d q
  | d, .termLam _ body => ProofReplayable s d body
  | d, .proofLam _ body => ProofReplayable s d body
  | d, .typeApp p tp => tp.plainWellFormed d = true ∧ ProofReplayable s d p
  | d, .typeLam body => ProofReplayable s (d + 1) body

/-- Store monotonicity under syntax interning and proof appending (environment,
fuel, and registered named proofs remain fixed). -/
structure StoreExtends (s t : Store) : Prop where
  authority : t.authority = s.authority
  env : t.env = s.env
  fuel : t.fuel = s.fuel
  named : t.namedProofs = s.namedProofs
  types : ∀ (i : Nat) (x : Tp), s.types[i]? = some x → t.types[i]? = some x
  terms : ∀ (i : Nat) (x : Tm), s.terms[i]? = some x → t.terms[i]? = some x
  contexts : ∀ (i : Nat) (x : Context), s.contexts[i]? = some x → t.contexts[i]? = some x
  proofs : ∀ (i : Nat) (x : ProofRow), s.proofs[i]? = some x → t.proofs[i]? = some x

theorem StoreExtends.refl (s : Store) : StoreExtends s s :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem StoreExtends.trans {a b c : Store} (h1 : StoreExtends a b) (h2 : StoreExtends b c) :
    StoreExtends a c :=
  ⟨h2.authority.trans h1.authority, h2.env.trans h1.env, h2.fuel.trans h1.fuel,
   h2.named.trans h1.named,
   fun i x h => h2.types i x (h1.types i x h),
   fun i x h => h2.terms i x (h1.terms i x h),
   fun i x h => h2.contexts i x (h1.contexts i x h),
   fun i x h => h2.proofs i x (h1.proofs i x h)⟩

theorem StoreExtends.replayable {s t : Store} (hext : StoreExtends s t) :
    ∀ {d pf}, ProofReplayable s d pf → ProofReplayable t d pf := by
  intro d pf
  induction pf generalizing d with
  | gpa _ => intro h; exact h
  | hyp _ => intro _; trivial
  | known name => intro h; simpa [ProofReplayable, Store.lookupNamedProof, hext.named] using h
  | termApp p _ ih => intro h; exact ih h
  | proofApp p q ihp ihq => rintro ⟨hp, hq⟩; exact ⟨ihp hp, ihq hq⟩
  | termLam _ b ih => intro h; exact ih h
  | proofLam _ b ih => intro h; exact ih h
  | typeApp p tp ih => rintro ⟨hwf, hp⟩; exact ⟨hwf, ih hp⟩
  | typeLam b ih => intro h; exact ih h

private theorem storeExtends_internType (s : Store) (tp : Tp) :
    StoreExtends s (s.internType tp).1 :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ h => internArray_preserves s.types tp h,
   fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

private theorem storeExtends_internTerm (s : Store) (tm : Tm) :
    StoreExtends s (s.internTerm tm).1 :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ h => h,
   fun _ _ h => internArray_preserves s.terms tm h, fun _ _ h => h, fun _ _ h => h⟩

private theorem storeExtends_internContext (s : Store) (ctx : Context) :
    StoreExtends s (s.internContext ctx).1 :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => h,
   fun _ _ h => internArray_preserves s.contexts ctx h, fun _ _ h => h⟩

private theorem storeExtends_appendProof (s : Store) (row : ProofRow) :
    StoreExtends s (appendProof s row).1 :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
   fun i x h => by
     have hlt : i < s.proofs.size := (Array.getElem?_eq_some_iff.mp h).1
     simpa [appendProof, array_getElem?_push_lt_eq s.proofs row hlt] using h⟩

/-- One live step in a fixed-environment resident session: either silent syntax
interning (types, terms, contexts) or an actual `LiveGuestViews.invoke` call in
any chosen view (`dag`, `flat`, or `frames`). -/
inductive LiveRun (v : View) : Store → Store → Prop where
  | refl (s : Store) : LiveRun v s s
  | internType {s s' : Store} (tp : Tp) : LiveRun v (s.internType tp).1 s' → LiveRun v s s'
  | internTerm {s s' : Store} (tm : Tm) : LiveRun v (s.internTerm tm).1 s' → LiveRun v s s'
  | internContext {s s' : Store} (ctx : Context) :
      LiveRun v (s.internContext ctx).1 s' → LiveRun v s s'
  | call {s mid s' : Store} {op : Op} {slots : List Slot} {id : Nat} :
      LiveGuestViews.invoke machine s v op slots = .ok (mid, id) →
      LiveRun v mid s' → LiveRun v s s'

theorem LiveRun.trans {v : View} {a b c : Store} (h1 : LiveRun v a b) (h2 : LiveRun v b c) :
    LiveRun v a c := by
  induction h1 with
  | refl _ => exact h2
  | internType tp _ ih => exact .internType tp (ih h2)
  | internTerm tm _ ih => exact .internTerm tm (ih h2)
  | internContext ctx _ ih => exact .internContext ctx (ih h2)
  | call hok _ ih => exact .call hok (ih h2)

theorem LiveRun.singleCall {v : View} {s s' : Store} {op : Op} {slots : List Slot} {id : Nat}
    (hok : LiveGuestViews.invoke machine s v op slots = .ok (s', id)) : LiveRun v s s' :=
  .call hok (.refl s')

private theorem source_to_live_aux {env : Environment} {f : Nat}
    {ctx : Context} {pf : Pf} {prop : Tm}
    (hprov : Proves env f ctx pf prop) (v : View) :
    ∀ {s : Store}, s.env = env → s.Valid → f ≤ s.fuel →
      ContextSupported (envSupport env) ctx.hypotheses →
      ProofReplayable s ctx.typeDepth pf →
    ∃ (s' : Store) (id : Nat) (row : ProofRow),
      LiveRun v s s' ∧ StoreExtends s s' ∧ s'.Valid ∧
      s'.proofs[id]? = some row ∧ row.context = ctx ∧ row.proposition = prop := by
  induction hprov with
  | @hyp ctx idx prop hget =>
      intro s henv hv _ hctx _
      let p1 := s.internContext ctx
      have he1 := storeExtends_internContext s ctx
      have hv1 := hv.internContext (by simpa [henv] using hctx)
      have hc1 : p1.1.contexts[p1.2]? = some ctx := s.internContext_get ctx
      have hcall : LiveGuestViews.invoke machine p1.1 v .hyp [⟨.context, p1.2⟩, ⟨.number, idx⟩] =
          .ok (appendProof p1.1 ⟨.hyp idx, ctx, prop, prop, []⟩) := by
        rw [view_triangle]
        simp [LiveGuestViews.direct, machine, signature, issue, hc1, hget]
      obtain ⟨hv2, _, _⟩ := invoke_valid hv1 hcall
      exact ⟨(appendProof p1.1 _).1, p1.1.proofs.size, ⟨.hyp idx, ctx, prop, prop, []⟩,
        .internContext ctx (.singleCall hcall),
        he1.trans (storeExtends_appendProof p1.1 _), hv2, by simp [appendProof], rfl, rfl⟩
  | @known ctx name src prop hlk hnorm =>
      intro s henv hv hfuel hctx hrep
      obtain ⟨namedId, hreg⟩ := hrep
      obtain ⟨nrow, hnrow, hpn, _⟩ := hv.namedValid name namedId hreg
      let p1 := s.internContext ctx
      have he1 := storeExtends_internContext s ctx
      have hv1 := hv.internContext (by simpa [henv] using hctx)
      have hc1 : p1.1.contexts[p1.2]? = some ctx := s.internContext_get ctx
      have hnormS : checkNorm p1.1.env p1.1.fuel src = .ok prop :=
        (checkNorm_ok_iff _ _ _ _).mpr
          (by rw [he1.env, henv, he1.fuel]; exact normalize_mono env src prop hfuel hnorm)
      have hcall : LiveGuestViews.invoke machine p1.1 v .known
          [⟨.context, p1.2⟩, ⟨.proof, namedId⟩] =
          .ok (appendProof p1.1 ⟨.known name, ctx, prop, src, [namedId]⟩) := by
        rw [view_triangle]
        have hpn1 : p1.1.proofs[namedId]? = some nrow := he1.proofs namedId nrow hnrow
        have hreg1 : p1.1.lookupNamedProof name = some namedId := by
          unfold Store.lookupNamedProof; rw [he1.named]; exact hreg
        have hlk1 : p1.1.env.lookupKnown? name = some src := by
          rw [he1.env, henv]; exact hlk
        simp [LiveGuestViews.direct, machine, signature, issue, hc1, hpn1, hpn, hreg1, hlk1, hnormS]
      obtain ⟨hv2, _, _⟩ := invoke_valid hv1 hcall
      exact ⟨(appendProof p1.1 _).1, p1.1.proofs.size, ⟨.known name, ctx, prop, src, [namedId]⟩,
        .internContext ctx (.singleCall hcall),
        he1.trans (storeExtends_appendProof p1.1 _), hv2, by simp [appendProof], rfl, rfl⟩
  | @termApp ctx pf arg body argNorm prop dom _ hty hdelta hnorm ih =>
      intro s henv hv hfuel hctx hrep
      obtain ⟨s1, pId, prow, hrun1, he1, hv1, hp1, hpc1, hpp1⟩ :=
        ih henv hv hfuel hctx hrep
      let p2 := s1.internContext ctx
      have he2 := storeExtends_internContext s1 ctx
      have hv2 := hv1.internContext (by simpa [he1.env, henv] using hctx)
      have hc2 : p2.1.contexts[p2.2]? = some ctx := s1.internContext_get ctx
      let p3 := p2.1.internTerm arg
      have he3 := storeExtends_internTerm p2.1 arg
      have hv3 := hv2.internTerm arg
      have hc3 : p3.1.contexts[p2.2]? = some ctx := he3.contexts p2.2 ctx hc2
      have ha3 : p3.1.terms[p3.2]? = some arg := p2.1.internTerm_get arg
      have hp3 : p3.1.proofs[pId]? = some prow :=
        he3.proofs pId prow (he2.proofs pId prow hp1)
      have henv3 : p3.1.env = env := he3.env.trans (he2.env.trans (he1.env.trans henv))
      have hfuel3 : f ≤ p3.1.fuel := by rw [he3.fuel, he2.fuel, he1.fuel]; exact hfuel
      have hty3 : inferTerm p3.1.env ctx.typeDepth ctx.terms arg = some dom := by
        simpa [henv3] using hty
      have hd3 : checkDeltaNorm p3.1.env p3.1.fuel arg = .ok argNorm :=
        (checkDeltaNorm_ok_iff _ _ _ _).mpr
          (by rw [henv3]; exact BudgetIndependent.delta_mono env arg argNorm hfuel3 hdelta)
      have hn3 : checkNorm p3.1.env p3.1.fuel (Tm.instantiate argNorm body) = .ok prop :=
        (checkNorm_ok_iff _ _ _ _).mpr
          (by rw [henv3]; exact normalize_mono env _ prop hfuel3 hnorm)
      have hcall : LiveGuestViews.invoke machine p3.1 v .termApp
          [⟨.context, p2.2⟩, ⟨.proof, pId⟩, ⟨.term, p3.2⟩] =
          .ok (appendProof p3.1 ⟨.termApp p3.2, ctx, prop, prop, [pId]⟩) := by
        rw [view_triangle]
        simp [LiveGuestViews.direct, machine, signature, issue, hc3, hp3, ha3, hpc1, hpp1,
          hty3, hd3, hn3]
      obtain ⟨hv4, _, _⟩ := invoke_valid hv3 hcall
      exact ⟨(appendProof p3.1 _).1, p3.1.proofs.size, ⟨.termApp p3.2, ctx, prop, prop, [pId]⟩,
        hrun1.trans (.internContext ctx (.internTerm arg (.singleCall hcall))),
        he1.trans (he2.trans (he3.trans (storeExtends_appendProof p3.1 _))),
        hv4, by simp [appendProof], rfl, rfl⟩
  | @proofApp ctx pff pfa dom cod _ _ ihf iha =>
      intro s henv hv hfuel hctx hrep
      obtain ⟨s1, pId, prow, hrun1, he1, hv1, hp1, hpc1, hpp1⟩ :=
        ihf henv hv hfuel hctx hrep.1
      have henv1 : s1.env = env := he1.env.trans henv
      have hfuel1 : f ≤ s1.fuel := by rw [he1.fuel]; exact hfuel
      obtain ⟨s2, qId, qrow, hrun2, he2, hv2, hq2, hqc2, hqp2⟩ :=
        iha henv1 hv1 hfuel1 hctx (he1.replayable hrep.2)
      let p3 := s2.internContext ctx
      have he3 := storeExtends_internContext s2 ctx
      have hv3 := hv2.internContext (by simpa [he2.env, henv1] using hctx)
      have hc3 : p3.1.contexts[p3.2]? = some ctx := s2.internContext_get ctx
      have hp3 : p3.1.proofs[pId]? = some prow :=
        he3.proofs pId prow (he2.proofs pId prow hp1)
      have hq3 : p3.1.proofs[qId]? = some qrow := he3.proofs qId qrow hq2
      have hcall : LiveGuestViews.invoke machine p3.1 v .proofApp
          [⟨.context, p3.2⟩, ⟨.proof, pId⟩, ⟨.proof, qId⟩] =
          .ok (appendProof p3.1 ⟨.proofApp, ctx, cod, cod, [pId, qId]⟩) := by
        rw [view_triangle]
        simp [LiveGuestViews.direct, machine, signature, issue, hc3, hp3, hq3, hpc1, hqc2,
          hpp1, hqp2]
      obtain ⟨hv4, _, _⟩ := invoke_valid hv3 hcall
      exact ⟨(appendProof p3.1 _).1, p3.1.proofs.size, ⟨.proofApp, ctx, cod, cod, [pId, qId]⟩,
        hrun1.trans (hrun2.trans (.internContext ctx (.singleCall hcall))),
        he1.trans (he2.trans (he3.trans (storeExtends_appendProof p3.1 _))),
        hv4, by simp [appendProof], rfl, rfl⟩
  | @termLam ctx tp bodyPf body hwf _ ih =>
      intro s henv hv hfuel hctx hrep
      have hctxB : ContextSupported (envSupport env) (ctx.termBinder tp).hypotheses :=
        hctx.shift 0 1
      obtain ⟨s1, bId, brow, hrun1, he1, hv1, hb1, hbc1, hbp1⟩ :=
        ih henv hv hfuel hctxB hrep
      let p2 := s1.internContext ctx
      have he2 := storeExtends_internContext s1 ctx
      have hv2 := hv1.internContext (by simpa [he1.env, henv] using hctx)
      have hc2 : p2.1.contexts[p2.2]? = some ctx := s1.internContext_get ctx
      let p3 := p2.1.internType tp
      have he3 := storeExtends_internType p2.1 tp
      have hv3 := hv2.internType tp
      have hc3 : p3.1.contexts[p2.2]? = some ctx := he3.contexts p2.2 ctx hc2
      have ht3 : p3.1.types[p3.2]? = some tp := p2.1.internType_get tp
      have hb3 : p3.1.proofs[bId]? = some brow :=
        he3.proofs bId brow (he2.proofs bId brow hb1)
      have hcall : LiveGuestViews.invoke machine p3.1 v .termLam
          [⟨.context, p2.2⟩, ⟨.type, p3.2⟩, ⟨.proof, bId⟩] =
          .ok (appendProof p3.1 ⟨.termLam p3.2, ctx, .all tp body, .all tp body, [bId]⟩) := by
        rw [view_triangle]
        simp [LiveGuestViews.direct, machine, signature, issue, hc3, ht3, hb3, hwf, hbc1, hbp1]
      obtain ⟨hv4, _, _⟩ := invoke_valid hv3 hcall
      exact ⟨(appendProof p3.1 _).1, p3.1.proofs.size,
        ⟨.termLam p3.2, ctx, .all tp body, .all tp body, [bId]⟩,
        hrun1.trans (.internContext ctx (.internType tp (.singleCall hcall))),
        he1.trans (he2.trans (he3.trans (storeExtends_appendProof p3.1 _))),
        hv4, by simp [appendProof], rfl, rfl⟩
  | @proofLam ctx src norm body bodyPf hty hnorm _ ih =>
      intro s henv hv hfuel hctx hrep
      have hwd : EnvWellDeclared env := by simpa [henv] using hv.wellDeclared
      have hnormSupp := normalize_support hwd
        (termSupport_subset_envSupport_of_inferTerm hty) hnorm
      have hctxB : ContextSupported (envSupport env) (ctx.proofBinder norm).hypotheses :=
        hctx.cons hnormSupp
      obtain ⟨s1, bId, brow, hrun1, he1, hv1, hb1, hbc1, hbp1⟩ :=
        ih henv hv hfuel hctxB hrep
      let p2 := s1.internContext ctx
      have he2 := storeExtends_internContext s1 ctx
      have hv2 := hv1.internContext (by simpa [he1.env, henv] using hctx)
      have hc2 : p2.1.contexts[p2.2]? = some ctx := s1.internContext_get ctx
      let p3 := p2.1.internTerm src
      have he3 := storeExtends_internTerm p2.1 src
      have hv3 := hv2.internTerm src
      have hc3 : p3.1.contexts[p2.2]? = some ctx := he3.contexts p2.2 ctx hc2
      have hs3 : p3.1.terms[p3.2]? = some src := p2.1.internTerm_get src
      have hb3 : p3.1.proofs[bId]? = some brow :=
        he3.proofs bId brow (he2.proofs bId brow hb1)
      have henv3 : p3.1.env = env := he3.env.trans (he2.env.trans (he1.env.trans henv))
      have hfuel3 : f ≤ p3.1.fuel := by rw [he3.fuel, he2.fuel, he1.fuel]; exact hfuel
      have hty3 : inferTerm p3.1.env ctx.typeDepth ctx.terms src = some .prop := by
        simpa [henv3] using hty
      have hn3 : checkNorm p3.1.env p3.1.fuel src = .ok norm :=
        (checkNorm_ok_iff _ _ _ _).mpr
          (by rw [henv3]; exact normalize_mono env src norm hfuel3 hnorm)
      have hcall : LiveGuestViews.invoke machine p3.1 v .proofLam
          [⟨.context, p2.2⟩, ⟨.term, p3.2⟩, ⟨.proof, bId⟩] =
          .ok (appendProof p3.1 ⟨.proofLam p3.2, ctx, .imp norm body, .imp norm body, [bId]⟩) := by
        rw [view_triangle]
        simp [LiveGuestViews.direct, machine, signature, issue, hc3, hs3, hb3, hty3, hn3,
          hbc1, hbp1]
      obtain ⟨hv4, _, _⟩ := invoke_valid hv3 hcall
      exact ⟨(appendProof p3.1 _).1, p3.1.proofs.size,
        ⟨.proofLam p3.2, ctx, .imp norm body, .imp norm body, [bId]⟩,
        hrun1.trans (.internContext ctx (.internTerm src (.singleCall hcall))),
        he1.trans (he2.trans (he3.trans (storeExtends_appendProof p3.1 _))),
        hv4, by simp [appendProof], rfl, rfl⟩
  | @typeApp ctx pf tp body _ ih =>
      intro s henv hv hfuel hctx hrep
      obtain ⟨hwf, hrepP⟩ := hrep
      obtain ⟨s1, pId, prow, hrun1, he1, hv1, hp1, hpc1, hpp1⟩ :=
        ih henv hv hfuel hctx hrepP
      let p2 := s1.internContext ctx
      have he2 := storeExtends_internContext s1 ctx
      have hv2 := hv1.internContext (by simpa [he1.env, henv] using hctx)
      have hc2 : p2.1.contexts[p2.2]? = some ctx := s1.internContext_get ctx
      let p3 := p2.1.internType tp
      have he3 := storeExtends_internType p2.1 tp
      have hv3 := hv2.internType tp
      have hc3 : p3.1.contexts[p2.2]? = some ctx := he3.contexts p2.2 ctx hc2
      have ht3 : p3.1.types[p3.2]? = some tp := p2.1.internType_get tp
      have hp3 : p3.1.proofs[pId]? = some prow :=
        he3.proofs pId prow (he2.proofs pId prow hp1)
      have hcall : LiveGuestViews.invoke machine p3.1 v .typeApp
          [⟨.context, p2.2⟩, ⟨.proof, pId⟩, ⟨.type, p3.2⟩] =
          .ok (appendProof p3.1 ⟨.typeApp p3.2, ctx, Tm.typeInstantiate tp body,
            Tm.typeInstantiate tp body, [pId]⟩) := by
        rw [view_triangle]
        simp [LiveGuestViews.direct, machine, signature, issue, hc3, hp3, ht3, hpc1, hwf, hpp1]
      obtain ⟨hv4, _, _⟩ := invoke_valid hv3 hcall
      exact ⟨(appendProof p3.1 _).1, p3.1.proofs.size,
        ⟨.typeApp p3.2, ctx, Tm.typeInstantiate tp body, Tm.typeInstantiate tp body, [pId]⟩,
        hrun1.trans (.internContext ctx (.internType tp (.singleCall hcall))),
        he1.trans (he2.trans (he3.trans (storeExtends_appendProof p3.1 _))),
        hv4, by simp [appendProof], rfl, rfl⟩
  | @typeLam ctx pf body ht hh _ ih =>
      intro s henv hv hfuel hctx hrep
      obtain ⟨s1, bId, brow, hrun1, he1, hv1, hb1, hbc1, hbp1⟩ :=
        ih henv hv hfuel (contextSupported_nil _) hrep
      let p2 := s1.internContext ctx
      have he2 := storeExtends_internContext s1 ctx
      have hv2 := hv1.internContext (by simpa [he1.env, henv] using hctx)
      have hc2 : p2.1.contexts[p2.2]? = some ctx := s1.internContext_get ctx
      have hb2 : p2.1.proofs[bId]? = some brow := he2.proofs bId brow hb1
      have hcall : LiveGuestViews.invoke machine p2.1 v .typeLam
          [⟨.context, p2.2⟩, ⟨.proof, bId⟩] =
          .ok (appendProof p2.1 ⟨.typeLam, ctx, .typeAll body, .typeAll body, [bId]⟩) := by
        rw [view_triangle]
        simp [LiveGuestViews.direct, machine, signature, issue, hc2, hb2, ht, hh, hbc1, hbp1]
      obtain ⟨hv3, _, _⟩ := invoke_valid hv2 hcall
      exact ⟨(appendProof p2.1 _).1, p2.1.proofs.size,
        ⟨.typeLam, ctx, .typeAll body, .typeAll body, [bId]⟩,
        hrun1.trans (.internContext ctx (.singleCall hcall)),
        he1.trans (he2.trans (storeExtends_appendProof p2.1 _)),
        hv3, by simp [appendProof], rfl, rfl⟩

/-- Witnessed source-to-live completeness: every `ProofJudgment.Proves`
derivation whose fuel fits within `s.fuel`, whose context hypotheses lie in the
declared support of `s.env`, and which satisfies `ProofReplayable` executes via
an actual `LiveRun v` trace (in DAG, flat, or frames) and issues a handle
denoting the exact judgment `(ctx, prop)`. -/
theorem source_to_live {s : Store} (hv : s.Valid) {f : Nat} (hfuel : f ≤ s.fuel)
    {ctx : Context} {pf : Pf} {prop : Tm}
    (hctx : ContextSupported (envSupport s.env) ctx.hypotheses)
    (hprov : Proves s.env f ctx pf prop) (hrep : ProofReplayable s ctx.typeDepth pf)
    (v : View) :
    ∃ (s' : Store) (id : Nat) (row : ProofRow),
      LiveRun v s s' ∧ StoreExtends s s' ∧ s'.Valid ∧
      s'.proofs[id]? = some row ∧ row.context = ctx ∧ row.proposition = prop :=
  source_to_live_aux hprov v rfl hv hfuel hctx hrep

end Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeStore

end
