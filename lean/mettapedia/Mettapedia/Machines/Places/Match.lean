module

public import Mettapedia.Machines.Places.Core
public import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.Operations
public import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.Patterns
public import Mettapedia.GSLT.LanguageDef.ConstructorLaws.Matching

/-!
# Zero-materialization binding-aware pattern matching on `Place`s

This module builds syntactic, scope-checked, and modulo-cancellation pattern
matchers directly over binding-aware suspended `Place` handles from
`Mettapedia.Machines.Places.Core`, without ever materializing subterms of the
target syntax:

1. **ABT syntax and shared-store bridges** (`termBindingSyntax`, `termBacking`,
   `thinningsStoreBacking`): equips `SignatureIndexedABT.Term` with a
   `BindingSyntax` instance and exposes canonical `Thinnings.Store`s directly
   as `Backing` instances.
2. **Syntactic zero-materialization matcher** (`matchPlace`, `matchWFPlace`,
   `placeLayer`, `placeMatcher`): matches `Thinnings.TreePat` against any
   `Place` via `openLayer` and `eqPlaceAt`, commuting exactly with
   `Thinnings.matchT` (`matchPlace_commutes`) and instantiating
   `OccurrenceCommits.Sources.TermLayer` and `Sources.Matcher` with soundness,
   completeness, minimality, and unitarity (`placeMatcher_sound`,
   `placeMatcher_complete`, `placeMatcher_minimal`, `placeMatcher_unitary`).
3. **Lazy scope-safety check and capture-avoiding scoped matching**
   (`noFreeInRange`, `noFreeBelow`, `matchPlaceScoped`): checks that no bound
   variable in a forbidden index window escapes a `Place` via `openLayer` alone
   (`noFreeBelow_iff`), and matches capture-avoiding patterns across binders
   using O(0) `Place` weakening for cross-depth repeated metavariables
   (`matchPlaceScoped_sound`, `matchPlaceScoped_complete`).
4. **Zero-materialization cancellation-modulo matching** (`CancelSpec`,
   `openCanonicalLayer`, `eqCanonicalPlaceAt`, `matchPlaceModulo`,
   `placeModuloLayer`, `placeModuloMatcher`): lazily peels canceling unary
   pairs `q(d(x)) = x` through `openCanonicalLayer`, lazily wraps `.app d [p]`
   in O(1) when matching `q(subpat)` against a non-canceling canonical `Place`,
   satisfies `Sources.Matcher.{Sound, Complete, Minimal}` modulo canonical
   equivalence (and equational congruence under `CancelSpec.Apart`), and
   bridges the 0-binder collection-free `Pattern` fragment directly to
   `ConstructorLaws.Laws.matchModulo`.
5. **Positive and negative controls** (`Controls`): non-linear cross-place
   matching, under-binder matching and capture rejection, arity/binder-count
   mismatch rejection, and `@`/`*` cancellation with lazy wrapping and finite
   termination.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources

/-! ## 1. `BindingSyntax` for `SignatureIndexedABT.Term` and `Thinnings.Store` backing -/

section TermSyntax

variable {H : Type}

/-- Convert ABT `Fields` to a standard list of `(binderCount, child)` pairs. -/
def fieldsToList : Fields H → List (Nat × Term H)
  | .nil => []
  | .cons k t rest => (k, t) :: fieldsToList rest

/-- Convert a list of `(binderCount, child)` pairs back to ABT `Fields`. -/
def listToFields : List (Nat × Term H) → Fields H
  | [] => .nil
  | (k, t) :: rest => .cons k t (listToFields rest)

@[simp] theorem listToFields_fieldsToList : ∀ fs : Fields H, listToFields (fieldsToList fs) = fs
  | .nil => rfl
  | .cons _ _ rest => by simp [fieldsToList, listToFields, listToFields_fieldsToList rest]

@[simp] theorem fieldsToList_listToFields : ∀ xs : List (Nat × Term H), fieldsToList (listToFields xs) = xs
  | [] => rfl
  | (_, _) :: rest => by simp [listToFields, fieldsToList, fieldsToList_listToFields rest]

theorem fieldsToList_injective : Function.Injective (fieldsToList (H := H)) := by
  intro a b h
  have := congrArg listToFields h
  simpa using this

/-- Split a `SignatureIndexedABT.Term` into one `NodeForm` layer. -/
def termSplit : Term H → NodeForm H (Term H)
  | .idx i => .bvar i
  | .node h fs => .op h (fieldsToList fs)

mutual
  /-- Node count of an abstract binding tree (strictly larger than the sum of
  its direct children's counts). -/
  def termNodes : Term H → Nat
    | .idx _ => 1
    | .node _ fs => fieldsNodes fs + 1

  /-- Sum of node counts across `Fields`. -/
  def fieldsNodes : Fields H → Nat
    | .nil => 0
    | .cons _ t rest => termNodes t + fieldsNodes rest
end

theorem fieldsToList_nodes_sum : ∀ fs : Fields H,
    ((fieldsToList fs).map Prod.snd |>.map termNodes).sum = fieldsNodes fs
  | .nil => rfl
  | .cons _ _ rest => by
    rw [fieldsToList, List.map_cons, List.map_cons, List.sum_cons, fieldsToList_nodes_sum rest]
    rfl

theorem fieldsToList_lift (c n : Nat) : ∀ fs : Fields H,
    fieldsToList (Term.Fields.lift c n fs) =
      (fieldsToList fs).map fun p => (p.1, Term.lift (c + p.1) n p.2)
  | .nil => rfl
  | .cons _ _ rest => by
    simp [Term.Fields.lift, fieldsToList, fieldsToList_lift c n rest]

mutual
  /-- Parallel de Bruijn substitution on `SignatureIndexedABT.Term`. -/
  def termSubst (σ : Nat → Term H) : Term H → Term H
    | .idx i => σ i
    | .node h fs => .node h (fieldsSubst σ fs)

  /-- Parallel de Bruijn substitution on `SignatureIndexedABT.Fields`. -/
  def fieldsSubst (σ : Nat → Term H) : Fields H → Fields H
    | .nil => .nil
    | .cons k t rest => .cons k (termSubst (upN Term.lift Term.idx k σ) t) (fieldsSubst σ rest)
end

theorem fieldsToList_subst (σ : Nat → Term H) : ∀ fs : Fields H,
    fieldsToList (fieldsSubst σ fs) =
      (fieldsToList fs).map fun p => (p.1, termSubst (upN Term.lift Term.idx p.1 σ) p.2)
  | .nil => rfl
  | .cons _ _ rest => by
    simp [fieldsSubst, fieldsToList, fieldsToList_subst σ rest]

/-- `BindingSyntax` instance for `SignatureIndexedABT.Term H`. Every head and
arity list is valid in unconstrained `Term H`. -/
def termBindingSyntax (H : Type) : BindingSyntax H (Term H) where
  validShape _ _ := True
  mkVar := Term.idx
  mkNode h fs := Term.node h (listToFields fs)
  split := termSplit
  split_injective := by
    intro a b h
    cases a <;> cases b <;> simp only [termSplit] at h
    · cases h; rfl
    · cases h
    · cases h
    · simp only [NodeForm.op.injEq] at h
      exact congrArg₂ Term.node h.1 (fieldsToList_injective h.2)
  split_valid _ _ _ _ := trivial
  split_mkVar _ := rfl
  split_mkNode h fs _ := by simp [termSplit]
  nodes := termNodes
  nodes_lt := by
    intro t
    cases t with
    | idx _ => simp [termSplit, NodeForm.fields, termNodes]
    | node _ fs =>
      simp only [termSplit, NodeForm.fields, termNodes, fieldsToList_nodes_sum]
      omega
  lift := Term.lift
  subst := termSubst
  split_lift := by
    intro c n t
    cases t with
    | idx i =>
      by_cases h : i < c <;> simp [Term.lift, termSplit, h]
    | node h fs =>
      simp only [Term.lift, termSplit, fieldsToList_lift]
  split_subst := by
    intro σ t
    cases t with
    | idx i => rfl
    | node h fs =>
      simp only [termSubst, termSplit, fieldsToList_subst]

theorem place_wellShaped_term {Node : Type} (p : Place Node H) :
    p.WellShaped (termBindingSyntax H) :=
  Place.wellShaped_of_unconstrained (fun _ _ => trivial) p

/-- Direct in-memory `Backing` for `SignatureIndexedABT.Term H`. -/
def termBacking (H : Type) : Backing (termBindingSyntax H) Unit (Term H) :=
  Backing.identity (termBindingSyntax H)

theorem fieldsToList_fieldsOfRefs (St : Thinnings.Store H) :
    ∀ fs : List (Nat × Thinnings.Ref),
      fieldsToList (Thinnings.fieldsOfRefs St fs) = fs.map fun x => (x.1, Thinnings.unfold St x.2)
  | [] => rfl
  | (_, _) :: rest => by
    simp [Thinnings.fieldsOfRefs, fieldsToList, fieldsToList_fieldsOfRefs St rest]

/-- Any canonical co-de-Bruijn `Thinnings.Store H` is a `Backing` for
`termBindingSyntax H` with zero-allocation `Thinnings.view` inspection. -/
def thinningsStoreBacking (H : Type) :
    Backing (termBindingSyntax H) { St : Thinnings.Store H // Thinnings.Canonical St } Thinnings.Ref where
  denoteNode St r := Thinnings.unfold St.1 r
  inspect St r :=
    match Thinnings.view St.1 r with
    | .idx n => .bvar n
    | .node h fs => .op h fs
  inspect_sound St r := by
    have hshows := Thinnings.view_spec St.2 r
    change (match Thinnings.view St.1 r with
      | .idx n => NodeForm.bvar n
      | .node h fs => NodeForm.op h fs).map (Thinnings.unfold St.1) =
      termSplit (Thinnings.unfold St.1 r)
    cases hv : Thinnings.view St.1 r with
    | idx n =>
      rw [hv] at hshows
      change Thinnings.unfold St.1 r = .idx n at hshows
      rw [hshows]
      rfl
    | node h fs =>
      rw [hv] at hshows
      obtain ⟨_, heq⟩ := hshows
      rw [heq]
      simp [NodeForm.map, termSplit, fieldsToList_fieldsOfRefs]

end TermSyntax

/-! ## 2. Syntactic binding-aware zero-materialization matcher (`matchPlace`) -/

section SyntacticMatch

variable {H T B Node Var : Type} {S : BindingSyntax H T}

/-- Scope well-formedness of a place substitution. -/
def SubstWF (σ : Subst Var (Nat × Place Node H)) : Prop :=
  ∀ v d p, σ v = some (d, p) → p.WF d

/-- Shape well-formedness of a place substitution against syntax `S`. -/
def SubstWellShaped (S : BindingSyntax H T) (σ : Subst Var (Nat × Place Node H)) : Prop :=
  ∀ v d p, σ v = some (d, p) → p.WellShaped S

/-- Combined scope and shape validity of a place substitution. -/
def SubstValid (S : BindingSyntax H T) (σ : Subst Var (Nat × Place Node H)) : Prop :=
  ∀ v d p, σ v = some (d, p) → p.Valid S d

theorem substValid_iff (σ : Subst Var (Nat × Place Node H)) :
    SubstValid S σ ↔ SubstWF σ ∧ SubstWellShaped S σ :=
  ⟨fun h => ⟨fun v d p hp => (h v d p hp).1, fun v d p hp => (h v d p hp).2⟩,
   fun ⟨hwf, hsh⟩ v d p hp => ⟨hwf v d p hp, hsh v d p hp⟩⟩

theorem substWellShaped_term (σ : Subst Var (Nat × Place Node H)) :
    SubstWellShaped (termBindingSyntax H) σ :=
  fun _ _ p _ => place_wellShaped_term p

/-- Denote a place substitution into a term substitution without changing its
domain. -/
def denoteSubst (V : Backing S B Node) (b : B)
    (σ : Subst Var (Nat × Place Node H)) : Subst Var T :=
  fun v => (σ v).map fun dp => denoteAt V b dp.1 dp.2

theorem denoteSubst_update [DecidableEq Var] (V : Backing S B Node) (b : B)
    (σ : Subst Var (Nat × Place Node H)) (v : Var) (d : Nat) (p : Place Node H) :
    denoteSubst V b (Function.update σ v (some (d, p))) =
      Function.update (denoteSubst V b σ) v (some (denoteAt V b d p)) := by
  funext w
  by_cases h : w = v
  · subst h; simp [denoteSubst]
  · simp [denoteSubst, Function.update, h]

theorem substWF_update [DecidableEq Var] {σ : Subst Var (Nat × Place Node H)}
    (hσ : SubstWF σ) {v : Var} {d : Nat} {p : Place Node H} (hp : p.WF d) :
    SubstWF (Function.update σ v (some (d, p))) := by
  intro w d' q hq
  by_cases h : w = v
  · subst h
    simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact hp
  · rw [Function.update_of_ne h] at hq
    exact hσ w d' q hq

theorem substWellShaped_update [DecidableEq Var] {σ : Subst Var (Nat × Place Node H)}
    (hσ : SubstWellShaped S σ) {v : Var} {d : Nat} {p : Place Node H} (hp : p.WellShaped S) :
    SubstWellShaped S (Function.update σ v (some (d, p))) := by
  intro w d' q hq
  by_cases h : w = v
  · subst h
    simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact hp
  · rw [Function.update_of_ne h] at hq
    exact hσ w d' q hq

mutual

  /-- Match a gather pattern against a `Place` at depth `d` without
  materializing any subterm: heads and children are exposed via `openLayer`,
  and repeated metavariables are compared via `eqPlaceAt`. -/
  def matchPlace [DecidableEq Var] [DecidableEq H]
      (V : Backing S B Node) (b : B) :
      Nat → TreePat H Var → Subst Var (Nat × Place Node H) → Place Node H →
      Option (Subst Var (Nat × Place Node H))
    | d, .mvar v, σ, p =>
      match σ v with
      | some (d', q) => if eqPlaceAt V b d' q d p then some σ else none
      | none => some (Function.update σ v (some (d, p)))
    | d, .idx n, σ, p =>
      match openLayer V b d p with
      | .bvar m => if m = n then some σ else none
      | .op _ _ => none
    | d, .node h ps, σ, p =>
      match openLayer V b d p with
      | .op h' fs => if h = h' then matchPlaceFields V b d ps σ fs else none
      | .bvar _ => none

  /-- Lockstep matching of `TreePatFields` against exposed `(binderCount, child)`
  fields, entering each field's `k` binders at depth `d + k`. -/
  def matchPlaceFields [DecidableEq Var] [DecidableEq H]
      (V : Backing S B Node) (b : B) :
      Nat → TreePatFields H Var → Subst Var (Nat × Place Node H) →
      List (Nat × Place Node H) → Option (Subst Var (Nat × Place Node H))
    | _, .nil, σ, [] => some σ
    | d, .cons k pat rest, σ, (k', child) :: fs =>
      if k = k' then
        (matchPlace V b (d + k) pat σ child).bind fun σ' =>
          matchPlaceFields V b d rest σ' fs
      else none
    | _, .nil, _, _ :: _ => none
    | _, .cons _ _ _, _, [] => none

end

mutual

  theorem matchPlace_wf [DecidableEq Var] [DecidableEq H]
      (V : Backing S B Node) (b : B) :
      ∀ (d : Nat) (pat : TreePat H Var) (σ τ : Subst Var (Nat × Place Node H)) (p : Place Node H),
        SubstWF σ → p.WF d → matchPlace V b d pat σ p = some τ → SubstWF τ
    | d, .mvar v, σ, τ, p, hσ, hp, h => by
      simp only [matchPlace] at h
      cases hv : σ v with
      | some dq =>
        simp only [hv] at h
        split at h
        · cases h; exact hσ
        · cases h
      | none =>
        simp only [hv] at h
        cases h
        exact substWF_update hσ hp
    | d, .idx n, σ, τ, p, hσ, _, h => by
      simp only [matchPlace] at h
      cases ho : openLayer V b d p with
      | bvar m =>
        simp only [ho] at h
        split at h
        · cases h; exact hσ
        · cases h
      | op _ _ => simp [ho] at h
    | d, .node hd ps, σ, τ, p, hσ, hp, h => by
      simp only [matchPlace] at h
      cases ho : openLayer V b d p with
      | bvar _ => simp [ho] at h
      | op hd' fs =>
        simp only [ho] at h
        split at h
        · have hfs : ∀ kc ∈ fs, kc.2.WF (d + kc.1) := fun kc hmem =>
            openLayer_wf V b d hp kc (by rw [ho]; exact hmem)
          exact matchPlaceFields_wf V b d ps σ τ fs hσ hfs h
        · cases h

  theorem matchPlaceFields_wf [DecidableEq Var] [DecidableEq H]
      (V : Backing S B Node) (b : B) :
      ∀ (d : Nat) (ps : TreePatFields H Var) (σ τ : Subst Var (Nat × Place Node H))
        (fs : List (Nat × Place Node H)),
        SubstWF σ → (∀ kc ∈ fs, kc.2.WF (d + kc.1)) →
        matchPlaceFields V b d ps σ fs = some τ → SubstWF τ
    | _, .nil, σ, τ, [], hσ, _, h => by
      simp only [matchPlaceFields, Option.some.injEq] at h
      subst h; exact hσ
    | _, .nil, _, _, _ :: _, _, _, h => by simp [matchPlaceFields] at h
    | _, .cons _ _ _, _, _, [], _, _, h => by simp [matchPlaceFields] at h
    | d, .cons k pat rest, σ, τ, (k', child) :: fs, hσ, hfs, h => by
      simp only [matchPlaceFields] at h
      split at h
      · rename_i hk
        subst hk
        cases h1 : matchPlace V b (d + k) pat σ child with
        | none => rw [h1] at h; cases h
        | some σ' =>
          rw [h1, Option.bind_some] at h
          have hσ' := matchPlace_wf V b (d + k) pat σ σ' child hσ
            (hfs (k, child) List.mem_cons_self) h1
          exact matchPlaceFields_wf V b d rest σ' τ fs hσ'
            (fun kc hmem => hfs kc (List.mem_cons_of_mem _ hmem)) h
      · cases h

end

mutual

  theorem matchPlace_wellShaped [DecidableEq Var] [DecidableEq H]
      (V : Backing S B Node) (b : B) :
      ∀ (d : Nat) (pat : TreePat H Var) (σ τ : Subst Var (Nat × Place Node H)) (p : Place Node H),
        SubstWellShaped S σ → p.WellShaped S → matchPlace V b d pat σ p = some τ →
        SubstWellShaped S τ
    | d, .mvar v, σ, τ, p, hσ, hp, h => by
      simp only [matchPlace] at h
      cases hv : σ v with
      | some dq =>
        simp only [hv] at h
        split at h
        · cases h; exact hσ
        · cases h
      | none =>
        simp only [hv] at h
        cases h
        exact substWellShaped_update hσ hp
    | d, .idx n, σ, τ, p, hσ, _, h => by
      simp only [matchPlace] at h
      cases ho : openLayer V b d p with
      | bvar m =>
        simp only [ho] at h
        split at h
        · cases h; exact hσ
        · cases h
      | op _ _ => simp [ho] at h
    | d, .node hd ps, σ, τ, p, hσ, hp, h => by
      simp only [matchPlace] at h
      cases ho : openLayer V b d p with
      | bvar _ => simp [ho] at h
      | op hd' fs =>
        simp only [ho] at h
        split at h
        · have hfs : ∀ kc ∈ fs, kc.2.WellShaped S := fun kc hmem =>
            openLayer_wellShaped V b d hp kc (by rw [ho]; exact hmem)
          exact matchPlaceFields_wellShaped V b d ps σ τ fs hσ hfs h
        · cases h

  theorem matchPlaceFields_wellShaped [DecidableEq Var] [DecidableEq H]
      (V : Backing S B Node) (b : B) :
      ∀ (d : Nat) (ps : TreePatFields H Var) (σ τ : Subst Var (Nat × Place Node H))
        (fs : List (Nat × Place Node H)),
        SubstWellShaped S σ → (∀ kc ∈ fs, kc.2.WellShaped S) →
        matchPlaceFields V b d ps σ fs = some τ → SubstWellShaped S τ
    | _, .nil, σ, τ, [], hσ, _, h => by
      simp only [matchPlaceFields, Option.some.injEq] at h
      subst h; exact hσ
    | _, .nil, _, _, _ :: _, _, _, h => by simp [matchPlaceFields] at h
    | _, .cons _ _ _, _, _, [], _, _, h => by simp [matchPlaceFields] at h
    | d, .cons k pat rest, σ, τ, (k', child) :: fs, hσ, hfs, h => by
      simp only [matchPlaceFields] at h
      split at h
      · rename_i hk
        subst hk
        cases h1 : matchPlace V b (d + k) pat σ child with
        | none => rw [h1] at h; cases h
        | some σ' =>
          rw [h1, Option.bind_some] at h
          have hσ' := matchPlace_wellShaped V b (d + k) pat σ σ' child hσ
            (hfs (k, child) List.mem_cons_self) h1
          exact matchPlaceFields_wellShaped V b d rest σ' τ fs hσ'
            (fun kc hmem => hfs kc (List.mem_cons_of_mem _ hmem)) h
      · cases h

end

theorem matchPlace_valid [DecidableEq Var] [DecidableEq H]
    (V : Backing S B Node) (b : B) {d : Nat} {pat : TreePat H Var}
    {σ τ : Subst Var (Nat × Place Node H)} {p : Place Node H}
    (hσ : SubstValid S σ) (hp : p.Valid S d) (h : matchPlace V b d pat σ p = some τ) :
    SubstValid S τ :=
  (substValid_iff τ).mpr
    ⟨matchPlace_wf V b d pat σ τ p ((substValid_iff σ).mp hσ).1 hp.1 h,
     matchPlace_wellShaped V b d pat σ τ p ((substValid_iff σ).mp hσ).2 hp.2 h⟩

mutual

  theorem matchPlace_extends_only [DecidableEq Var] [DecidableEq H]
      (V : Backing S B Node) (b : B) :
      ∀ (d : Nat) (pat : TreePat H Var) (σ τ : Subst Var (Nat × Place Node H)) (p : Place Node H),
        matchPlace V b d pat σ p = some τ →
        Extends σ τ ∧ ∀ v, v ∉ pat.vars → τ v = σ v
    | d, .mvar v, σ, τ, p, h => by
      simp only [matchPlace] at h
      cases hv : σ v with
      | some dq =>
        simp only [hv] at h
        split at h
        · cases h; exact ⟨Extends.refl _, fun _ _ => rfl⟩
        · cases h
      | none =>
        simp only [hv] at h
        cases h
        refine ⟨fun w x hw => ?_, fun w hnot => ?_⟩
        · have hne : w ≠ v := fun heq => by rw [heq, hv] at hw; cases hw
          simp [Function.update, hne, hw]
        · have hne : w ≠ v := by simpa [TreePat.vars] using hnot
          simp [Function.update, hne]
    | d, .idx n, σ, τ, p, h => by
      simp only [matchPlace] at h
      cases ho : openLayer V b d p with
      | bvar m =>
        simp only [ho] at h
        split at h
        · cases h; exact ⟨Extends.refl _, fun _ _ => rfl⟩
        · cases h
      | op _ _ => simp [ho] at h
    | d, .node hd ps, σ, τ, p, h => by
      simp only [matchPlace] at h
      cases ho : openLayer V b d p with
      | bvar _ => simp [ho] at h
      | op hd' fs =>
        simp only [ho] at h
        split at h
        · obtain ⟨hext, honly⟩ := matchPlaceFields_extends_only V b d ps σ τ fs h
          exact ⟨hext, fun v hnot => honly v (by simpa [TreePat.vars] using hnot)⟩
        · cases h

  theorem matchPlaceFields_extends_only [DecidableEq Var] [DecidableEq H]
      (V : Backing S B Node) (b : B) :
      ∀ (d : Nat) (ps : TreePatFields H Var) (σ τ : Subst Var (Nat × Place Node H))
        (fs : List (Nat × Place Node H)),
        matchPlaceFields V b d ps σ fs = some τ →
        Extends σ τ ∧ ∀ v, v ∉ ps.vars → τ v = σ v
    | _, .nil, σ, τ, [], h => by
      simp only [matchPlaceFields, Option.some.injEq] at h
      subst h
      exact ⟨Extends.refl _, fun _ _ => rfl⟩
    | _, .nil, _, _, _ :: _, h => by simp [matchPlaceFields] at h
    | _, .cons _ _ _, _, _, [], h => by simp [matchPlaceFields] at h
    | d, .cons k pat rest, σ, τ, (k', child) :: fs, h => by
      simp only [matchPlaceFields] at h
      split at h
      · rename_i hk
        subst hk
        cases h1 : matchPlace V b (d + k) pat σ child with
        | none => rw [h1] at h; cases h
        | some σ' =>
          rw [h1, Option.bind_some] at h
          obtain ⟨g1, o1⟩ := matchPlace_extends_only V b (d + k) pat σ σ' child h1
          obtain ⟨g2, o2⟩ := matchPlaceFields_extends_only V b d rest σ' τ fs h
          refine ⟨g1.trans g2, fun v hnot => ?_⟩
          simp only [TreePatFields.vars, Finset.mem_union, not_or] at hnot
          rw [o2 v hnot.2, o1 v hnot.1]
      · cases h

end

/-- Helper to convert exposed `(binderCount, Place)` fields to `SignatureIndexedABT.Fields`. -/
def denoteFields (V : Backing (termBindingSyntax H) B Node) (b : B) (d : Nat) :
    List (Nat × Place Node H) → Fields H
  | [] => .nil
  | (k, c) :: rest => .cons k (denoteAt V b (d + k) c) (denoteFields V b d rest)

theorem fieldsToList_denoteFields (V : Backing (termBindingSyntax H) B Node) (b : B) (d : Nat) :
    ∀ fs : List (Nat × Place Node H),
      fieldsToList (denoteFields V b d fs) = fs.map fun p => (p.1, denoteAt V b (d + p.1) p.2)
  | [] => rfl
  | (_, _) :: rest => by
    simp [denoteFields, fieldsToList, fieldsToList_denoteFields V b d rest]

theorem openLayer_denoteAt_term (V : Backing (termBindingSyntax H) B Node) (b : B) (d : Nat)
    {p : Place Node H} (hp : p.WF d) :
    match openLayer V b d p with
    | .bvar m => denoteAt V b d p = .idx m
    | .op h fs => denoteAt V b d p = .node h (denoteFields V b d fs) := by
  have hs := openLayer_denoteAt V b d hp (place_wellShaped_term p)
  cases ho : openLayer V b d p with
  | bvar m =>
    rw [ho] at hs
    apply (termBindingSyntax H).split_injective
    exact hs.symm
  | op h fs =>
    rw [ho] at hs
    apply (termBindingSyntax H).split_injective
    change termSplit (denoteAt V b d p) = .op h (fieldsToList (denoteFields V b d fs))
    rw [fieldsToList_denoteFields]
    exact hs.symm

mutual

  /-- **Exact commutation with `Thinnings.matchT`**: running the
  zero-materialization `matchPlace` on any `Backing` for `termBindingSyntax H`
  and denoting the resulting substitution equals running `Thinnings.matchT`
  directly on the denoted terms. -/
  theorem matchPlace_commutes [DecidableEq Var] [DecidableEq H]
      (V : Backing (termBindingSyntax H) B Node) (b : B) :
      ∀ (d : Nat) (pat : TreePat H Var) (σ : Subst Var (Nat × Place Node H)) (p : Place Node H),
        SubstWF σ → p.WF d →
        (matchPlace V b d pat σ p).map (denoteSubst V b) =
          Thinnings.matchT pat (denoteSubst V b σ) (denoteAt V b d p)
    | d, .mvar v, σ, p, hσ, hp => by
      simp only [matchPlace, Thinnings.matchT]
      cases hv : σ v with
      | some dq =>
        obtain ⟨d', q⟩ := dq
        have hq := hσ v d' q hv
        have hdv : denoteSubst V b σ v = some (denoteAt V b d' q) := by simp [denoteSubst, hv]
        simp only [hdv]
        have heq := eqPlaceAt_iff V b hq (place_wellShaped_term q) hp (place_wellShaped_term p)
        by_cases htest : eqPlaceAt V b d' q d p = true
        · rw [ite_eq_left htest, ite_eq_left (heq.mp htest)]; rfl
        · rw [ite_eq_right htest, ite_eq_right (fun e => htest (heq.mpr e))]; rfl
      | none =>
        have hdv : denoteSubst V b σ v = none := by simp [denoteSubst, hv]
        simp only [hdv, Option.map_some, denoteSubst_update]
    | d, .idx n, σ, p, _, hp => by
      have hlayer := openLayer_denoteAt_term V b d hp
      simp only [matchPlace]
      cases ho : openLayer V b d p with
      | bvar m =>
        rw [ho] at hlayer
        simp only [Thinnings.matchT, hlayer, Term.idx.injEq]
        by_cases hm : m = n <;> simp [hm]
      | op h fs =>
        rw [ho] at hlayer
        simp [Thinnings.matchT, hlayer]
    | d, .node hd ps, σ, p, hσ, hp => by
      have hlayer := openLayer_denoteAt_term V b d hp
      simp only [matchPlace]
      cases ho : openLayer V b d p with
      | bvar m =>
        rw [ho] at hlayer
        rw [hlayer]
        rfl
      | op hd' fs =>
        rw [ho] at hlayer
        rw [hlayer]
        change (if hd = hd' then matchPlaceFields V b d ps σ fs else none).map (denoteSubst V b) =
          if hd = hd' then Thinnings.matchFieldsT ps (denoteSubst V b σ) (denoteFields V b d fs)
          else none
        by_cases he : hd = hd'
        · rw [ite_eq_left he, ite_eq_left he]
          have hfs : ∀ kc ∈ fs, kc.2.WF (d + kc.1) := fun kc hmem =>
            openLayer_wf V b d hp kc (by rw [ho]; exact hmem)
          exact matchPlaceFields_commutes V b d ps σ fs hσ hfs
        · rw [ite_eq_right he, ite_eq_right he]; rfl

  theorem matchPlaceFields_commutes [DecidableEq Var] [DecidableEq H]
      (V : Backing (termBindingSyntax H) B Node) (b : B) :
      ∀ (d : Nat) (ps : TreePatFields H Var) (σ : Subst Var (Nat × Place Node H))
        (fs : List (Nat × Place Node H)),
        SubstWF σ → (∀ kc ∈ fs, kc.2.WF (d + kc.1)) →
        (matchPlaceFields V b d ps σ fs).map (denoteSubst V b) =
          Thinnings.matchFieldsT ps (denoteSubst V b σ) (denoteFields V b d fs)
    | _, .nil, σ, [], _, _ => rfl
    | _, .nil, _, _ :: _, _, _ => rfl
    | _, .cons _ _ _, _, [], _, _ => rfl
    | d, .cons k pat rest, σ, (k', child) :: fs, hσ, hfs => by
      simp only [matchPlaceFields, denoteFields, Thinnings.matchFieldsT]
      by_cases hk : k = k'
      · rw [ite_eq_left hk, ite_eq_left hk]
        subst hk
        have hchild : child.WF (d + k) := hfs (k, child) List.mem_cons_self
        have h1 := matchPlace_commutes V b (d + k) pat σ child hσ hchild
        cases hm : matchPlace V b (d + k) pat σ child with
        | none =>
          rw [hm, Option.map_none] at h1
          rw [← h1]
          rfl
        | some σ' =>
          rw [hm, Option.map_some] at h1
          rw [← h1, Option.bind_some, Option.bind_some]
          have hσ' := matchPlace_wf V b (d + k) pat σ σ' child hσ hchild hm
          exact matchPlaceFields_commutes V b d rest σ' fs hσ'
            (fun kc hmem => hfs kc (List.mem_cons_of_mem _ hmem))
      · rw [ite_eq_right hk, ite_eq_right hk]; rfl

end

/-! ### `OccurrenceCommits.Sources.TermLayer` and `Matcher` on `WFPlace` -/

/-- Denotation of a bundled `WFPlace`. -/
def denoteWF (V : Backing S B Node) (b : B) (x : WFPlace S Node) : T :=
  denoteAt V b x.depth x.place

/-- Denotation of a `WFPlace` substitution. -/
def denoteWFSubst (V : Backing S B Node) (b : B) (σ : Subst Var (WFPlace S Node)) : Subst Var T :=
  fun v => (σ v).map (denoteWF V b)

/-- Denotational equivalence of `WFPlace`s behind `(V, b)`. -/
def PlaceEq (V : Backing S B Node) (b : B) (x y : WFPlace S Node) : Prop :=
  denoteWF V b x = denoteWF V b y

theorem placeEq_equivalence (V : Backing S B Node) (b : B) :
    Equivalence (PlaceEq V b) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

theorem substEquiv_placeEq_iff (V : Backing S B Node) (b : B)
    {σ τ : Subst Var (WFPlace S Node)} :
    SubstEquiv (PlaceEq V b) σ τ ↔ denoteWFSubst V b σ = denoteWFSubst V b τ := by
  constructor
  · intro h
    funext v
    rcases optionRel_iff.mp (h v) with ⟨h1, h2⟩ | ⟨x, y, h1, h2, hrel⟩
    · simp [denoteWFSubst, h1, h2]
    · simp [denoteWFSubst, h1, h2, PlaceEq] at hrel ⊢; exact hrel
  · intro h v
    have hv := congrFun h v
    simp only [denoteWFSubst] at hv
    cases hx : σ v <;> cases hy : τ v <;> simp [hx, hy] at hv
    · exact Option.Rel.none
    · exact Option.Rel.some hv

/-- Drop erased proof fields from a `WFPlace` substitution. -/
def forgetWF (σ : Subst Var (WFPlace S Node)) : Subst Var (Nat × Place Node H) :=
  fun v => (σ v).map fun x => (x.depth, x.place)

theorem forgetWF_wf (σ : Subst Var (WFPlace S Node)) : SubstWF (forgetWF σ) := by
  intro v d p h
  simp only [forgetWF, Option.map_eq_some_iff] at h
  obtain ⟨x, _, hx⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
  exact x.wf

theorem forgetWF_wellShaped (σ : Subst Var (WFPlace S Node)) :
    SubstWellShaped S (forgetWF σ) := by
  intro v d p h
  simp only [forgetWF, Option.map_eq_some_iff] at h
  obtain ⟨x, _, hx⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
  exact x.shaped

theorem denoteSubst_forgetWF (V : Backing S B Node) (b : B)
    (σ : Subst Var (WFPlace S Node)) :
    denoteSubst V b (forgetWF σ) = denoteWFSubst V b σ := by
  funext v
  simp only [denoteSubst, forgetWF, denoteWFSubst]
  cases σ v <;> rfl

/-- Re-attach erased validity proofs to a place substitution. -/
def attachWF (τ : Subst Var (Nat × Place Node H))
    (hwf : SubstWF τ) (hsh : SubstWellShaped S τ) : Subst Var (WFPlace S Node) :=
  fun v =>
    match h : τ v with
    | none => none
    | some (d, p) => some ⟨d, p, hwf v d p h, hsh v d p h⟩

theorem denoteWFSubst_attachWF (V : Backing S B Node) (b : B)
    (τ : Subst Var (Nat × Place Node H)) (hwf : SubstWF τ) (hsh : SubstWellShaped S τ) :
    denoteWFSubst V b (attachWF τ hwf hsh) = denoteSubst V b τ := by
  funext v
  simp only [denoteWFSubst, attachWF, denoteSubst]
  split <;> rename_i h <;> simp [h, denoteWF]

theorem extends_attachWF {σ : Subst Var (WFPlace S Node)}
    {τ : Subst Var (Nat × Place Node H)} (hwf : SubstWF τ) (hsh : SubstWellShaped S τ)
    (hext : Extends (forgetWF σ) τ) : Extends σ (attachWF τ hwf hsh) := by
  intro v x hx
  have hf : forgetWF σ v = some (x.depth, x.place) := by simp [forgetWF, hx]
  have hτ : τ v = some (x.depth, x.place) := hext v (x.depth, x.place) hf
  simp only [attachWF]
  split
  · rename_i hnone; rw [hτ] at hnone; cases hnone
  · rename_i d p hsome
    rw [hτ] at hsome
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
    rfl

theorem only_attachWF {σ : Subst Var (WFPlace S Node)}
    {τ : Subst Var (Nat × Place Node H)} (hwf : SubstWF τ) (hsh : SubstWellShaped S τ)
    {v : Var} (heq : τ v = forgetWF σ v) : attachWF τ hwf hsh v = σ v := by
  simp only [attachWF]
  split
  · rename_i hnone
    rw [hnone] at heq
    cases hx : σ v with
    | none => rfl
    | some x => simp [forgetWF, hx] at heq
  · rename_i d p hsome
    rw [hsome] at heq
    cases hx : σ v with
    | none => simp [forgetWF, hx] at heq
    | some x =>
      simp only [forgetWF, hx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rfl

/-- Computable zero-materialization matcher returning valid `WFPlace`
substitutions. -/
def matchWFPlace [DecidableEq Var] [DecidableEq H]
    (V : Backing S B Node) (b : B)
    (pat : TreePat H Var) (σ : Subst Var (WFPlace S Node)) (t : WFPlace S Node) :
    Option (Subst Var (WFPlace S Node)) :=
  match h : matchPlace V b t.depth pat (forgetWF σ) t.place with
  | none => none
  | some τ =>
    some (attachWF τ
      (matchPlace_wf V b t.depth pat (forgetWF σ) τ t.place (forgetWF_wf σ) t.wf h)
      (matchPlace_wellShaped V b t.depth pat (forgetWF σ) τ t.place (forgetWF_wellShaped σ) t.shaped h))

theorem matchWFPlace_commutes [DecidableEq Var] [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B)
    (pat : TreePat H Var) (σ : Subst Var (WFPlace (termBindingSyntax H) Node))
    (t : WFPlace (termBindingSyntax H) Node) :
    (matchWFPlace V b pat σ t).map (denoteWFSubst V b) =
      Thinnings.matchT pat (denoteWFSubst V b σ) (denoteWF V b t) := by
  unfold matchWFPlace
  have hcomm := matchPlace_commutes V b t.depth pat (forgetWF σ) t.place (forgetWF_wf σ) t.wf
  rw [denoteSubst_forgetWF] at hcomm
  split
  · rename_i hnone
    rw [hnone] at hcomm
    exact hcomm
  · rename_i τ hsome
    rw [hsome] at hcomm
    simp only [Option.map_some, denoteWFSubst_attachWF]
    exact hcomm

/-- Project an optional denoted term back into the `WFPlace` carrier of a
read-only `Backing`. -/
noncomputable def placeInstTerm
    (V : Backing (termBindingSyntax H) B Node) (b : B)
    (mt : Option (Term H)) : Option (WFPlace (termBindingSyntax H) Node) :=
  letI := Classical.propDecidable
  if h : ∃ u : WFPlace (termBindingSyntax H) Node, mt = some (denoteWF V b u) then
    some (Classical.choose h)
  else none

/-- Semantic instantiation of a `TreePat` into the `WFPlace` carrier of an
arbitrary read-only `Backing` for `termBindingSyntax H`. -/
noncomputable def placeInst
    (V : Backing (termBindingSyntax H) B Node) (b : B)
    (σ : Subst Var (WFPlace (termBindingSyntax H) Node)) (pat : TreePat H Var) :
    Option (WFPlace (termBindingSyntax H) Node) :=
  placeInstTerm V b (pat.inst (denoteWFSubst V b σ))

/-- **`WFPlace`s over any `Backing` form an `OccurrenceCommits.Sources.TermLayer`**
modulo denotational equivalence `PlaceEq V b`. -/
noncomputable def placeLayer (Var : Type) [DecidableEq Var]
    (V : Backing (termBindingSyntax H) B Node) (b : B) :
    TermLayer Var (WFPlace (termBindingSyntax H) Node) (TreePat H Var) where
  E := PlaceEq V b
  equivalence := placeEq_equivalence V b
  vars := TreePat.vars
  inst := placeInst V b
  inst_bound := by
    intro σ pat hsome v hv
    unfold placeInst placeInstTerm at hsome
    split at hsome
    · rename_i hex
      obtain ⟨u, hu⟩ := hex
      have hb := (TreePat.inst_isSome (denoteWFSubst V b σ) pat).mp (by rw [hu]; rfl) v hv
      simp only [denoteWFSubst, Option.isSome_map] at hb
      exact hb
    · cases hsome
  inst_local := by
    intro σ τ pat hsame
    have hinst : pat.inst (denoteWFSubst V b σ) = pat.inst (denoteWFSubst V b τ) :=
      TreePat.inst_local _ _ pat fun v hv => by simp [denoteWFSubst, hsame v hv]
    exact congrArg (placeInstTerm V b) hinst
  inst_congr := by
    intro σ τ pat hrel
    have hinst : pat.inst (denoteWFSubst V b σ) = pat.inst (denoteWFSubst V b τ) := by
      apply TreePat.inst_local
      intro v hv
      rcases optionRel_iff.mp (hrel v hv) with ⟨h1, h2⟩ | ⟨x, y, h1, h2, he⟩
      · simp [denoteWFSubst, h1, h2]
      · simp [denoteWFSubst, h1, h2, PlaceEq] at he ⊢; exact he
    change Option.Rel (PlaceEq V b) (placeInstTerm V b _) (placeInstTerm V b _)
    rw [hinst]
    exact optionRel_refl (placeEq_equivalence V b) _

theorem placeLayer_solves_iff [DecidableEq Var]
    (V : Backing (termBindingSyntax H) B Node) (b : B)
    (σ : Subst Var (WFPlace (termBindingSyntax H) Node)) (pat : TreePat H Var)
    (t : WFPlace (termBindingSyntax H) Node) :
    (placeLayer Var V b).Solves σ pat t ↔ pat.inst (denoteWFSubst V b σ) = some (denoteWF V b t) := by
  constructor
  · rintro ⟨u, hinst, heq⟩
    change placeInstTerm V b (pat.inst (denoteWFSubst V b σ)) = some u at hinst
    unfold placeInstTerm at hinst
    split at hinst
    · rename_i hex
      cases hinst
      have hspec := Classical.choose_spec hex
      rw [hspec]
      exact congrArg some heq
    · cases hinst
  · intro hinst
    have hex : ∃ u : WFPlace (termBindingSyntax H) Node,
        pat.inst (denoteWFSubst V b σ) = some (denoteWF V b u) := ⟨t, hinst⟩
    refine ⟨Classical.choose hex, ?_, ?_⟩
    · change placeInstTerm V b (pat.inst (denoteWFSubst V b σ)) = some (Classical.choose hex)
      unfold placeInstTerm
      rw [dite_eq_left hex]
    · have hspec := Classical.choose_spec hex
      exact Option.some.inj (hspec.symm.trans hinst)

/-- Whenever every `Term H` is representable by some `WFPlace` behind `(V, b)`
(for example, for `termBacking H`), `placeLayer Var V b` is `Total`. -/
theorem placeLayer_total_of_surjective [DecidableEq Var]
    (V : Backing (termBindingSyntax H) B Node) (b : B)
    (hsurj : ∀ t : Term H, ∃ u : WFPlace (termBindingSyntax H) Node, denoteWF V b u = t) :
    (placeLayer Var V b).Total := by
  intro σ pat hbound
  have hbound' : ∀ v ∈ pat.vars, (denoteWFSubst V b σ v).isSome := by
    intro v hv
    simp [denoteWFSubst, hbound v hv]
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ((TreePat.inst_isSome _ pat).mpr hbound')
  obtain ⟨u, rfl⟩ := hsurj t
  have hex : ∃ u : WFPlace (termBindingSyntax H) Node,
      pat.inst (denoteWFSubst V b σ) = some (denoteWF V b u) := ⟨u, ht⟩
  change (placeInstTerm V b (pat.inst (denoteWFSubst V b σ))).isSome = true
  unfold placeInstTerm
  rw [dite_eq_left hex]
  rfl

/-- Zero-materialization `OccurrenceCommits.Sources.Matcher` over `WFPlace`. -/
def placeMatcher [DecidableEq Var] [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) :
    Matcher Var (WFPlace (termBindingSyntax H) Node) (TreePat H Var) :=
  fun pat σ t => (matchWFPlace V b pat σ t).toList

theorem placeMatcher_sound [DecidableEq Var] [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) :
    Matcher.Sound (placeLayer Var V b) (placeMatcher (Var := Var) V b) := by
  intro pat σ t τ hmem
  simp only [placeMatcher, Option.mem_toList] at hmem
  have hcomm := matchWFPlace_commutes V b pat σ t
  rw [hmem, Option.map_some] at hcomm
  obtain ⟨_, _, hinst⟩ := Thinnings.matchT_sound pat (denoteWFSubst V b σ)
    (denoteWFSubst V b τ) (denoteWF V b t) hcomm.symm
  unfold matchWFPlace at hmem
  split at hmem
  · cases hmem
  · rename_i τ₀ hm
    cases hmem
    obtain ⟨hext, honly⟩ := matchPlace_extends_only V b t.depth pat (forgetWF σ) τ₀ t.place hm
    refine ⟨extends_attachWF _ _ hext, fun v hnot => only_attachWF _ _ (honly v hnot), ?_⟩
    exact (placeLayer_solves_iff V b _ pat t).mpr hinst

theorem placeMatcher_complete [DecidableEq Var] [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) :
    Matcher.Complete (placeLayer Var V b) (placeMatcher (Var := Var) V b) := by
  intro pat σ σ' t τ' hsame hstep
  have hσeq : denoteWFSubst V b σ = denoteWFSubst V b σ' :=
    (substEquiv_placeEq_iff V b).mp hsame
  have hinst : pat.inst (denoteWFSubst V b τ') = some (denoteWF V b t) :=
    (placeLayer_solves_iff V b τ' pat t).mp hstep.solves
  have hext : Extends (denoteWFSubst V b σ') (denoteWFSubst V b τ') := by
    intro v x hx
    simp only [denoteWFSubst, Option.map_eq_some_iff] at hx ⊢
    obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨w, hstep.extends_ v w hw, rfl⟩
  have honly : ∀ v, v ∉ pat.vars → denoteWFSubst V b τ' v = denoteWFSubst V b σ' v := by
    intro v hnot
    simp [denoteWFSubst, hstep.only v hnot]
  have hT := Thinnings.matchT_complete pat (denoteWFSubst V b σ') (denoteWFSubst V b τ')
    (denoteWF V b t) hext honly hinst
  have hcomm := matchWFPlace_commutes V b pat σ t
  rw [hσeq, hT] at hcomm
  obtain ⟨τ, hτ, hden⟩ := Option.map_eq_some_iff.mp hcomm
  refine ⟨τ, by simp [placeMatcher, hτ], (substEquiv_placeEq_iff V b).mpr hden⟩

theorem placeMatcher_minimal [DecidableEq Var] [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) :
    Matcher.Minimal (placeLayer Var V b) (placeMatcher (Var := Var) V b) := by
  intro pat σ t
  cases matchWFPlace V b pat σ t <;> simp [placeMatcher]

theorem placeMatcher_unitary [DecidableEq Var] [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) :
    Matcher.Unitary (placeMatcher (Var := Var) V b) := by
  intro pat σ t
  cases matchWFPlace V b pat σ t <;> simp [placeMatcher]

end SyntacticMatch

/-! ## 3. Lazy scope-safety check (`noFreeBelow`) and capture-avoiding scoped matching -/

section ScopeCheck

variable {H T B Node Var : Type} {S : BindingSyntax H T}

/-- Check a boolean predicate over `(binderCount, child)` fields carrying an
erased termination invariant `P`. -/
def allFieldsP {A : Type} (P : Nat × A → Prop)
    (check : (kc : Nat × A) → P kc → Bool) :
    (xs : List (Nat × A)) → (∀ x ∈ xs, P x) → Bool
  | [], _ => true
  | kc :: rest, h =>
    check kc (h kc List.mem_cons_self) &&
      allFieldsP P check rest (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem allFieldsP_iff {A : Type} {P : Nat × A → Prop}
    {check : (kc : Nat × A) → P kc → Bool}
    {R : Nat × A → Prop}
    (hcheck : ∀ kc h, check kc h = true ↔ R kc) :
    ∀ (xs : List (Nat × A)) (hxs : ∀ x ∈ xs, P x),
      allFieldsP P check xs hxs = true ↔ ∀ kc ∈ xs, R kc
  | [], _ => by simp [allFieldsP]
  | kc :: rest, hxs => by
    simp only [allFieldsP, Bool.and_eq_true, hcheck, List.mem_cons, forall_eq_or_imp]
    exact and_congr_right fun _ => allFieldsP_iff hcheck rest _

/-- Semantic check on any `BindingSyntax H T`: no free de Bruijn index in
`[lo, lo + len)` occurs in `t`. Locally bound variables (`< lo`) and outer
variables (`≥ lo + len`) are permitted. -/
def termNoFreeInRange (S : BindingSyntax H T) (lo len : Nat) (t : T) : Bool :=
  match h : S.split t with
  | .bvar i => decide (i < lo ∨ lo + len ≤ i)
  | .op _ fs =>
    allFieldsP
      (fun kc => S.nodes kc.2 < S.nodes t)
      (fun kc _ => termNoFreeInRange S (lo + kc.1) len kc.2)
      fs
      (fun kc hmem => S.nodes_child_lt h hmem)
termination_by S.nodes t

/-- Semantic check on `BindingSyntax H T`: no free de Bruijn index `< cutoff`
occurs in `t`. -/
def termNoFreeBelow (S : BindingSyntax H T) (cutoff : Nat) (t : T) : Bool :=
  termNoFreeInRange S 0 cutoff t

/-- Zero-materialization check on `Place`: no free de Bruijn index in
`[lo, lo + len)` occurs in `denoteAt V b d p`, traversing lazily via
`openLayer` and terminating by `placeHeight`. -/
def noFreeInRange (V : Backing S B Node) (b : B) (d lo len : Nat) (p : Place Node H) : Bool :=
  match h : openLayer V b d p with
  | .bvar i => decide (i < lo ∨ lo + len ≤ i)
  | .op _ fs =>
    allFieldsP
      (fun kc => placeHeight V b kc.2 < placeHeight V b p)
      (fun kc _ => noFreeInRange V b (d + kc.1) (lo + kc.1) len kc.2)
      fs
      (fun kc hmem => openLayer_height_lt V b d p kc (by rw [h]; exact hmem))
termination_by placeHeight V b p

/-- Zero-materialization scope-safety check: no free de Bruijn index `< cutoff`
occurs in `denoteAt V b d p`. -/
def noFreeBelow (V : Backing S B Node) (b : B) (d cutoff : Nat) (p : Place Node H) : Bool :=
  noFreeInRange V b d 0 cutoff p

/-- Exact equivalence of `noFreeInRange` with `termNoFreeInRange` for any
`BindingSyntax H T` and `Backing S B Node`. -/
theorem noFreeInRange_iff (V : Backing S B Node) (b : B)
    {d lo len : Nat} {p : Place Node H} (hwf : p.WF d) (hsh : p.WellShaped S) :
    noFreeInRange V b d lo len p = true ↔
      termNoFreeInRange S lo len (denoteAt V b d p) = true := by
  induction hht : placeHeight V b p using Nat.strongRecOn generalizing d lo p with
  | ind ht ih =>
    rw [noFreeInRange, termNoFreeInRange]
    have hopen := openLayer_denoteAt V b d hwf hsh
    split
    · rename_i i hlo
      rw [hlo] at hopen
      split
      · rename_i i' hst
        rw [hst] at hopen
        cases hopen
        rfl
      · rename_i _ _ hst
        rw [hst] at hopen
        cases hopen
    · rename_i hd fs hlo
      rw [hlo] at hopen
      split
      · rename_i i' hst
        rw [hst] at hopen
        cases hopen
      · rename_i hd' fs' hst
        rw [hst] at hopen
        simp only [NodeForm.mapWithBinders, NodeForm.op.injEq] at hopen
        obtain ⟨_, hfs_eq⟩ := hopen
        rw [allFieldsP_iff (R := fun kc => noFreeInRange V b (d + kc.1) (lo + kc.1) len kc.2 = true)
              (fun _ _ => Iff.rfl),
            allFieldsP_iff (R := fun kc => termNoFreeInRange S (lo + kc.1) len kc.2 = true)
              (fun _ _ => Iff.rfl)]
        rw [← hfs_eq]
        constructor
        · intro hall kc' hmem'
          obtain ⟨kc, hmem, rfl⟩ := List.mem_map.mp hmem'
          have hlt : placeHeight V b kc.2 < ht :=
            hht ▸ openLayer_height_lt V b d p kc (by rw [hlo]; exact hmem)
          have hwk := openLayer_wf V b d hwf kc (by rw [hlo]; exact hmem)
          have hsk := openLayer_wellShaped V b d hsh kc (by rw [hlo]; exact hmem)
          exact (ih _ hlt hwk hsk rfl).mp (hall kc hmem)
        · intro hall kc hmem
          have hlt : placeHeight V b kc.2 < ht :=
            hht ▸ openLayer_height_lt V b d p kc (by rw [hlo]; exact hmem)
          have hwk := openLayer_wf V b d hwf kc (by rw [hlo]; exact hmem)
          have hsk := openLayer_wellShaped V b d hsh kc (by rw [hlo]; exact hmem)
          exact (ih _ hlt hwk hsk rfl).mpr (hall (kc.1, denoteAt V b (d + kc.1) kc.2)
            (List.mem_map.mpr ⟨kc, hmem, rfl⟩))

theorem noFreeBelow_iff_syntax (V : Backing S B Node) (b : B)
    {d cutoff : Nat} {p : Place Node H} (hwf : p.WF d) (hsh : p.WellShaped S) :
    noFreeBelow V b d cutoff p = true ↔
      termNoFreeBelow S cutoff (denoteAt V b d p) = true :=
  noFreeInRange_iff V b hwf hsh

/-- Free-variable absence predicate on `SignatureIndexedABT.Term H`: no index
`< cutoff` occurs free in `t`. -/
def TermNoFreeBelow (cutoff : Nat) (t : Term H) : Prop :=
  ∀ i < cutoff, Thinnings.freeAt t i = false

theorem termNoFreeInRange_iff_freeAt (lo len : Nat) (t : Term H) :
    termNoFreeInRange (termBindingSyntax H) lo len t = true ↔
      ∀ i, lo ≤ i → i < lo + len → Thinnings.freeAt t i = false := by
  induction hn : termNodes t using Nat.strongRecOn generalizing lo t with
  | ind n ih =>
    rw [termNoFreeInRange]
    cases t with
    | idx k =>
      simp only [termBindingSyntax, termSplit, decide_eq_true_eq, Thinnings.freeAt_idx,
        decide_eq_false_iff_not]
      constructor
      · intro h i hlo hhi hki
        subst hki; omega
      · intro h
        by_contra hcon
        have hlo : lo ≤ k := by omega
        have hhi : k < lo + len := by omega
        exact h k hlo hhi rfl
    | node hd fs =>
      change allFieldsP
        (fun kc => (termBindingSyntax H).nodes kc.2 < (termBindingSyntax H).nodes (.node hd fs))
        (fun kc _ => termNoFreeInRange (termBindingSyntax H) (lo + kc.1) len kc.2)
        (fieldsToList fs) _ = true ↔ _
      rw [allFieldsP_iff (R := fun kc => termNoFreeInRange (termBindingSyntax H) (lo + kc.1) len kc.2 = true)
            (fun _ _ => Iff.rfl)]
      have hsub : ∀ kc ∈ fieldsToList fs, termNodes kc.2 < n := by
        intro kc hmem
        have hlt := (termBindingSyntax H).nodes_child_lt (t := .node hd fs) (hs := rfl) hmem
        simpa [termBindingSyntax, hn] using hlt
      have hfields : ∀ (gs : Fields H), (∀ kc ∈ fieldsToList gs, termNodes kc.2 < n) →
          ((∀ kc ∈ fieldsToList gs, termNoFreeInRange (termBindingSyntax H) (lo + kc.1) len kc.2 = true) ↔
            ∀ i, lo ≤ i → i < lo + len → Thinnings.fieldsFreeAt gs i = false) := by
        let rec aux : ∀ (gs : Fields H), (∀ kc ∈ fieldsToList gs, termNodes kc.2 < n) →
            ((∀ kc ∈ fieldsToList gs, termNoFreeInRange (termBindingSyntax H) (lo + kc.1) len kc.2 = true) ↔
              ∀ i, lo ≤ i → i < lo + len → Thinnings.fieldsFreeAt gs i = false)
          | .nil, _ => by simp [fieldsToList, Thinnings.fieldsFreeAt_nil]
          | .cons k child rest, hgs => by
            simp only [fieldsToList, List.mem_cons, forall_eq_or_imp, Thinnings.fieldsFreeAt_cons,
              Bool.or_eq_false_iff]
            have hchild_lt : termNodes child < n := hgs (k, child) (by simp [fieldsToList])
            have hrest_lt : ∀ kc ∈ fieldsToList rest, termNodes kc.2 < n := fun kc hm =>
              hgs kc (by simp [fieldsToList, hm])
            rw [ih _ hchild_lt (lo + k) child rfl, aux rest hrest_lt]
            constructor
            · rintro ⟨hc, hr⟩ i hlo hhi
              exact ⟨hc (i + k) (by omega) (by omega), hr i hlo hhi⟩
            · intro hall
              refine ⟨fun j hlo hhi => ?_, fun i hlo hhi => (hall i hlo hhi).2⟩
              have := (hall (j - k) (by omega) (by omega)).1
              rwa [show j - k + k = j by omega] at this
        exact aux
      simpa only [Thinnings.freeAt_node] using hfields fs hsub

/-- **Scope-safety theorem for `Term H`:** `noFreeBelow V b d cutoff p = true`
iff no index `< cutoff` occurs free in `denoteAt V b d p`. -/
theorem noFreeBelow_iff (V : Backing (termBindingSyntax H) B Node) (b : B)
    {d cutoff : Nat} {p : Place Node H} (hwf : p.WF d) :
    noFreeBelow V b d cutoff p = true ↔ TermNoFreeBelow cutoff (denoteAt V b d p) := by
  rw [noFreeBelow_iff_syntax V b hwf (place_wellShaped_term p), termNoFreeBelow,
    termNoFreeInRange_iff_freeAt]
  simp only [TermNoFreeBelow, Nat.zero_le, Nat.zero_add, forall_true_left]

/-! ### Lowering and capture-avoiding scoped matching (`matchPlaceScoped`) -/

mutual
  /-- Lower every free index `≥ lo` by `k` (assuming no free index lies in
  `[lo, lo + k)`). -/
  def lowerTerm (lo k : Nat) : Term H → Term H
    | .idx i => .idx (if i < lo then i else i - k)
    | .node h fs => .node h (lowerFields lo k fs)

  def lowerFields (lo k : Nat) : Fields H → Fields H
    | .nil => .nil
    | .cons b t rest => .cons b (lowerTerm (lo + b) k t) (lowerFields lo k rest)
end

mutual
  theorem lowerTerm_lift (lo k : Nat) : ∀ t : Term H, lowerTerm lo k (Term.lift lo k t) = t
    | .idx i => by
      by_cases hi : i < lo
      · simp [Term.lift, lowerTerm, hi]
      · have h2 : ¬ i + k < lo := by omega
        simp [Term.lift, lowerTerm, hi, h2]
    | .node h fs => by
      simp only [Term.lift, lowerTerm, lowerFields_lift lo k fs]

  theorem lowerFields_lift (lo k : Nat) : ∀ fs : Fields H,
      lowerFields lo k (Term.Fields.lift lo k fs) = fs
    | .nil => rfl
    | .cons b t rest => by
      simp only [Term.Fields.lift, lowerFields, lowerTerm_lift (lo + b) k t,
        lowerFields_lift lo k rest]
end

mutual
  theorem lift_lowerTerm (lo k : Nat) : ∀ (t : Term H),
      (∀ i, lo ≤ i → i < lo + k → Thinnings.freeAt t i = false) →
      Term.lift lo k (lowerTerm lo k t) = t
    | .idx n, h => by
      simp only [lowerTerm, Term.lift]
      by_cases hn : n < lo
      · simp [hn]
      · have hge : lo + k ≤ n := by
          by_contra hlt
          have := h n (by omega) (by omega)
          simp at this
        have hsub : ¬ n - k < lo := by omega
        simp only [ite_eq_right hn, ite_eq_right hsub, Term.idx.injEq]
        omega
    | .node hd fs, h => by
      simp only [lowerTerm, Term.lift]
      congr 1
      exact lift_lowerFields lo k fs (by simpa [Thinnings.freeAt_node] using h)

  theorem lift_lowerFields (lo k : Nat) : ∀ (fs : Fields H),
      (∀ i, lo ≤ i → i < lo + k → Thinnings.fieldsFreeAt fs i = false) →
      Term.Fields.lift lo k (lowerFields lo k fs) = fs
    | .nil, _ => rfl
    | .cons b t rest, h => by
      simp only [lowerFields, Term.Fields.lift]
      have ht : ∀ i, lo + b ≤ i → i < lo + b + k → Thinnings.freeAt t i = false := by
        intro i h1 h2
        have h' := h (i - b) (by omega) (by omega)
        simp only [Thinnings.fieldsFreeAt_cons, Bool.or_eq_false_iff] at h'
        have heq : i - b + b = i := by omega
        rw [heq] at h'
        exact h'.1
      have hr : ∀ i, lo ≤ i → i < lo + k → Thinnings.fieldsFreeAt rest i = false := by
        intro i h1 h2
        have h' := h i h1 h2
        simp only [Thinnings.fieldsFreeAt_cons, Bool.or_eq_false_iff] at h'
        exact h'.2
      rw [lift_lowerTerm (lo + b) k t ht, lift_lowerFields lo k rest hr]
end

theorem freeAt_lift_zero_false (k : Nat) (t : Term H) :
    TermNoFreeBelow k (Term.lift 0 k t) := by
  intro i hi
  rw [Thinnings.lift_zero_eq_rename]
  cases h : Thinnings.freeAt (Thinnings.rename (Thin.dropN k []) t) i with
  | false => rfl
  | true =>
    obtain ⟨j, _, hs⟩ := (Thinnings.freeAt_rename (Thin.dropN k []) t i).mp h
    rw [Thin.sel_dropN, Thin.sel_nil] at hs
    omega

theorem term_lift_zero_injective (k : Nat) {s t : Term H}
    (h : Term.lift 0 k s = Term.lift 0 k t) : s = t := by
  have h1 := congrArg (lowerTerm 0 k) h
  rwa [lowerTerm_lift, lowerTerm_lift] at h1

theorem termNoFreeBelow_iff_exists_lift (k : Nat) (t : Term H) :
    TermNoFreeBelow k t ↔ ∃ t₀, Term.lift 0 k t₀ = t := by
  constructor
  · intro h
    exact ⟨lowerTerm 0 k t, lift_lowerTerm 0 k t (fun i _ hi => h i (by omega))⟩
  · rintro ⟨t₀, rfl⟩
    exact freeAt_lift_zero_false k t₀

mutual
  /-- Capture-avoiding instantiation of a pattern at relative binder depth `rel`:
  a root-level metavariable value `σ v` is lifted by `rel` past the pattern's
  enclosing binders. -/
  def instScoped (rel : Nat) (σ : Subst Var (Term H)) :
      TreePat H Var → Option (Term H)
    | .mvar v => (σ v).map (Term.lift 0 rel)
    | .idx n => some (.idx n)
    | .node h fs => (instFieldsScoped rel σ fs).map (.node h)

  def instFieldsScoped (rel : Nat) (σ : Subst Var (Term H)) :
      TreePatFields H Var → Option (Fields H)
    | .nil => some .nil
    | .cons k p rest =>
      match instScoped (rel + k) σ p, instFieldsScoped rel σ rest with
      | some t, some ts => some (.cons k t ts)
      | _, _ => none
end

mutual
  theorem instScoped_local [DecidableEq Var] (rel : Nat)
      (σ τ : Subst Var (Term H)) (pat : TreePat H Var)
      (hsame : ∀ v ∈ pat.vars, σ v = τ v) :
      instScoped rel σ pat = instScoped rel τ pat := by
    cases pat with
    | mvar v =>
      simpa [instScoped, TreePat.vars] using
        congrArg (Option.map (Term.lift 0 rel)) (hsame v (by simp [TreePat.vars]))
    | idx _ => rfl
    | node h fs =>
      simp only [instScoped]
      rw [instFieldsScoped_local rel σ τ fs hsame]

  theorem instFieldsScoped_local [DecidableEq Var] (rel : Nat)
      (σ τ : Subst Var (Term H)) (fs : TreePatFields H Var)
      (hsame : ∀ v ∈ fs.vars, σ v = τ v) :
      instFieldsScoped rel σ fs = instFieldsScoped rel τ fs := by
    cases fs with
    | nil => rfl
    | cons k p rest =>
      simp only [instFieldsScoped]
      rw [instScoped_local (rel + k) σ τ p
            (fun v hv => hsame v (by simp [TreePatFields.vars, hv])),
          instFieldsScoped_local rel σ τ rest
            (fun v hv => hsame v (by simp [TreePatFields.vars, hv]))]
end

mutual
  theorem instScoped_isSome [DecidableEq Var] (rel : Nat)
      (σ : Subst Var (Term H)) (pat : TreePat H Var) :
      (instScoped rel σ pat).isSome ↔ ∀ v ∈ pat.vars, (σ v).isSome := by
    cases pat with
    | mvar v => simp [instScoped, TreePat.vars]
    | idx _ => simp [instScoped, TreePat.vars]
    | node _ fs =>
      simp only [instScoped, TreePat.vars, Option.isSome_map]
      exact instFieldsScoped_isSome rel σ fs

  theorem instFieldsScoped_isSome [DecidableEq Var] (rel : Nat)
      (σ : Subst Var (Term H)) (fs : TreePatFields H Var) :
      (instFieldsScoped rel σ fs).isSome ↔ ∀ v ∈ fs.vars, (σ v).isSome := by
    cases fs with
    | nil => simp [instFieldsScoped, TreePatFields.vars]
    | cons k p rest =>
      simp only [instFieldsScoped, TreePatFields.vars, Finset.mem_union]
      have hp := instScoped_isSome (rel + k) σ p
      have hr := instFieldsScoped_isSome rel σ rest
      constructor
      · intro h v hv
        cases ep : instScoped (rel + k) σ p with
        | none => rw [ep] at h; simp at h
        | some t =>
          cases er : instFieldsScoped rel σ rest with
          | none => rw [ep, er] at h; simp at h
          | some ts =>
            rcases hv with hv | hv
            · exact hp.mp (by rw [ep]; rfl) v hv
            · exact hr.mp (by rw [er]; rfl) v hv
      · intro h
        obtain ⟨t, et⟩ := Option.isSome_iff_exists.mp (hp.mpr fun v hv => h v (Or.inl hv))
        obtain ⟨ts, ets⟩ := Option.isSome_iff_exists.mp (hr.mpr fun v hv => h v (Or.inr hv))
        rw [et, ets]; rfl
end

theorem instScoped_extends [DecidableEq Var] {rel : Nat} {σ τ : Subst Var (Term H)}
    {pat : TreePat H Var} {t : Term H} (hinst : instScoped rel σ pat = some t)
    (hext : Extends σ τ) : instScoped rel τ pat = some t := by
  rw [← hinst]
  refine (instScoped_local rel σ τ pat fun v hv => ?_).symm
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp
    ((instScoped_isSome rel σ pat).mp (by rw [hinst]; rfl) v hv)
  rw [ha, hext v a ha]

/-- Well-formedness of a scoped place substitution relative to pattern root
depth `d`: every binding `(rel, p)` is scope-valid at `d + rel` and does not
capture any of the `rel` inner bound variables. -/
def SubstScopedWF (V : Backing S B Node) (b : B) (d : Nat)
    (σ : Subst Var (Nat × Place Node H)) : Prop :=
  ∀ v rel p, σ v = some (rel, p) → p.WF (d + rel) ∧ noFreeBelow V b (d + rel) rel p = true

/-- Denote a capture-free scoped substitution at root depth `d` into root-level
`Term H` values by lowering each binding `(rel, p)` by `rel`. -/
def denoteScopedSubst (V : Backing (termBindingSyntax H) B Node) (b : B) (d : Nat)
    (σ : Subst Var (Nat × Place Node H)) : Subst Var (Term H) :=
  fun v => (σ v).map fun rp => lowerTerm 0 rp.1 (denoteAt V b (d + rp.1) rp.2)

theorem denoteScopedSubst_update [DecidableEq Var]
    (V : Backing (termBindingSyntax H) B Node) (b : B) (d : Nat)
    (σ : Subst Var (Nat × Place Node H)) (v : Var) (rel : Nat) (p : Place Node H) :
    denoteScopedSubst V b d (Function.update σ v (some (rel, p))) =
      Function.update (denoteScopedSubst V b d σ) v
        (some (lowerTerm 0 rel (denoteAt V b (d + rel) p))) := by
  funext w
  by_cases h : w = v
  · subst h; simp [denoteScopedSubst]
  · simp [denoteScopedSubst, Function.update, h]

mutual

  /-- **Capture-avoiding zero-materialization matcher (`matchPlaceScoped`)**:
  matches `pat` at pattern-root depth `d` under `rel` inner binders.
  * Rejects any metavariable binding whose matched `Place` captures any of the
    `rel` inner bound variables (`noFreeBelow V b (d + rel) rel p`).
  * Compares repeated metavariables across different binder depths `rel'` and
    `rel` using O(0) `Place` weakening at common depth `d + rel' + rel`! -/
  def matchPlaceScoped [DecidableEq Var] [DecidableEq H]
      (V : Backing S B Node) (b : B) (d : Nat) :
      Nat → TreePat H Var → Subst Var (Nat × Place Node H) → Place Node H →
      Option (Subst Var (Nat × Place Node H))
    | rel, .mvar v, σ, p =>
      if noFreeBelow V b (d + rel) rel p then
        match σ v with
        | some (rel', q) =>
          if eqPlaceAt V b (d + rel' + rel) q (d + rel + rel') p then some σ else none
        | none => some (Function.update σ v (some (rel, p)))
      else none
    | rel, .idx n, σ, p =>
      match openLayer V b (d + rel) p with
      | .bvar m => if m = n then some σ else none
      | .op _ _ => none
    | rel, .node h ps, σ, p =>
      match openLayer V b (d + rel) p with
      | .op h' fs => if h = h' then matchPlaceFieldsScoped V b d rel ps σ fs else none
      | .bvar _ => none

  def matchPlaceFieldsScoped [DecidableEq Var] [DecidableEq H]
      (V : Backing S B Node) (b : B) (d : Nat) :
      Nat → TreePatFields H Var → Subst Var (Nat × Place Node H) →
      List (Nat × Place Node H) → Option (Subst Var (Nat × Place Node H))
    | _, .nil, σ, [] => some σ
    | rel, .cons k pat rest, σ, (k', child) :: fs =>
      if k = k' then
        (matchPlaceScoped V b d (rel + k) pat σ child).bind fun σ' =>
          matchPlaceFieldsScoped V b d rel rest σ' fs
      else none
    | _, .nil, _, _ :: _ => none
    | _, .cons _ _ _, _, [] => none

end

/-- Cross-depth weakening equality lemma: for capture-free places `q` at
`d + rel'` and `p` at `d + rel`, `eqPlaceAt` at common depth `d + rel' + rel`
decides equality of their lowered root-level terms with zero shifting. -/
theorem eqPlaceAt_crossDepth_iff [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) (d rel' rel : Nat)
    {q p : Place Node H}
    (hq : q.WF (d + rel')) (hqnf : noFreeBelow V b (d + rel') rel' q = true)
    (hp : p.WF (d + rel)) (hpnf : noFreeBelow V b (d + rel) rel p = true) :
    eqPlaceAt V b (d + rel' + rel) q (d + rel + rel') p = true ↔
      lowerTerm 0 rel' (denoteAt V b (d + rel') q) =
      lowerTerm 0 rel (denoteAt V b (d + rel) p) := by
  have hqwf' : q.WF (d + rel' + rel) := Place.wf_mono (Nat.le_add_right _ _) hq
  have hpwf' : p.WF (d + rel + rel') := Place.wf_mono (Nat.le_add_right _ _) hp
  rw [eqPlaceAt_iff V b hqwf' (place_wellShaped_term q) hpwf' (place_wellShaped_term p)]
  have hwkq := denoteAt_weaken V b (Nat.le_add_right (d + rel') rel) hq (place_wellShaped_term q)
  have hwkp := denoteAt_weaken V b (Nat.le_add_right (d + rel) rel') hp (place_wellShaped_term p)
  rw [Nat.add_sub_cancel_left] at hwkq hwkp
  rw [hwkq, hwkp]
  have hqlift : Term.lift 0 rel' (lowerTerm 0 rel' (denoteAt V b (d + rel') q)) =
      denoteAt V b (d + rel') q :=
    lift_lowerTerm 0 rel' _ (fun i _ hi => ((noFreeBelow_iff V b hq).mp hqnf) i (by omega))
  have hplift : Term.lift 0 rel (lowerTerm 0 rel (denoteAt V b (d + rel) p)) =
      denoteAt V b (d + rel) p :=
    lift_lowerTerm 0 rel _ (fun i _ hi => ((noFreeBelow_iff V b hp).mp hpnf) i (by omega))
  change Term.lift 0 rel (denoteAt V b (d + rel') q) =
      Term.lift 0 rel' (denoteAt V b (d + rel) p) ↔ _
  conv_lhs => rw [← hqlift, ← hplift]
  have hc1 := (termBindingSyntax H).lift_comp (lowerTerm 0 rel' (denoteAt V b (d + rel') q)) 0 rel' rel
  have hc2 := (termBindingSyntax H).lift_comp (lowerTerm 0 rel (denoteAt V b (d + rel) p)) 0 rel rel'
  change Term.lift 0 rel (Term.lift 0 rel' _) = Term.lift 0 (rel' + rel) _ at hc1
  change Term.lift 0 rel' (Term.lift 0 rel _) = Term.lift 0 (rel + rel') _ at hc2
  rw [hc1, hc2, Nat.add_comm rel rel']
  exact ⟨term_lift_zero_injective (rel' + rel), congrArg (Term.lift 0 (rel' + rel))⟩

mutual

  /-- **Soundness of `matchPlaceScoped`**: every accepted match preserves
  capture-free scope validity, extends `σ`, binds only `pat.vars`, and
  instantiates `pat` (capture-avoidingly) to `denoteAt V b (d + rel) p`. -/
  theorem matchPlaceScoped_sound [DecidableEq Var] [DecidableEq H]
      (V : Backing (termBindingSyntax H) B Node) (b : B) (d : Nat) :
      ∀ (rel : Nat) (pat : TreePat H Var) (σ τ : Subst Var (Nat × Place Node H)) (p : Place Node H),
        SubstScopedWF V b d σ → p.WF (d + rel) →
        matchPlaceScoped V b d rel pat σ p = some τ →
        SubstScopedWF V b d τ ∧ Extends σ τ ∧ (∀ v, v ∉ pat.vars → τ v = σ v) ∧
          instScoped rel (denoteScopedSubst V b d τ) pat = some (denoteAt V b (d + rel) p)
    | rel, .mvar v, σ, τ, p, hσ, hp, h => by
      simp only [matchPlaceScoped] at h
      by_cases hnf : noFreeBelow V b (d + rel) rel p = true
      · rw [ite_eq_left hnf] at h
        have hlift : Term.lift 0 rel (lowerTerm 0 rel (denoteAt V b (d + rel) p)) =
            denoteAt V b (d + rel) p :=
          lift_lowerTerm 0 rel _ (fun i _ hi => ((noFreeBelow_iff V b hp).mp hnf) i (by omega))
        cases hv : σ v with
        | some rq =>
          obtain ⟨rel', q⟩ := rq
          simp only [hv] at h
          by_cases heq : eqPlaceAt V b (d + rel' + rel) q (d + rel + rel') p = true
          · rw [ite_eq_left heq] at h
            cases h
            obtain ⟨hqwf, hqnf⟩ := hσ v rel' q hv
            have hlow := (eqPlaceAt_crossDepth_iff V b d rel' rel hqwf hqnf hp hnf).mp heq
            refine ⟨hσ, Extends.refl _, fun _ _ => rfl, ?_⟩
            simp only [instScoped, denoteScopedSubst, hv, Option.map_some, hlow, hlift]
          · rw [ite_eq_right heq] at h; cases h
        | none =>
          simp only [hv] at h
          cases h
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro w r' q' hq'
            by_cases hw : w = v
            · subst hw
              simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hq'
              obtain ⟨rfl, rfl⟩ := hq'
              exact ⟨hp, hnf⟩
            · rw [Function.update_of_ne hw] at hq'
              exact hσ w r' q' hq'
          · intro w x hx
            have hne : w ≠ v := fun heq => by rw [heq, hv] at hx; cases hx
            simp [Function.update, hne, hx]
          · intro w hnot
            have hne : w ≠ v := by simpa [TreePat.vars] using hnot
            simp [Function.update, hne]
          · simp [instScoped, denoteScopedSubst_update, hlift]
      · rw [ite_eq_right hnf] at h; cases h
    | rel, .idx n, σ, τ, p, hσ, hp, h => by
      have hlayer := openLayer_denoteAt_term V b (d + rel) hp
      simp only [matchPlaceScoped] at h
      cases ho : openLayer V b (d + rel) p with
      | bvar m =>
        simp only [ho] at h hlayer
        split at h
        · rename_i hm
          subst hm; cases h
          exact ⟨hσ, Extends.refl _, fun _ _ => rfl, by simp [instScoped, hlayer]⟩
        · cases h
      | op _ _ => simp [ho] at h
    | rel, .node hd ps, σ, τ, p, hσ, hp, h => by
      have hlayer := openLayer_denoteAt_term V b (d + rel) hp
      simp only [matchPlaceScoped] at h
      cases ho : openLayer V b (d + rel) p with
      | bvar _ => simp [ho] at h
      | op hd' fs =>
        simp only [ho] at h hlayer
        split at h
        · rename_i hhd
          subst hhd
          have hfs : ∀ kc ∈ fs, kc.2.WF (d + rel + kc.1) := fun kc hmem =>
            openLayer_wf V b (d + rel) hp kc (by rw [ho]; exact hmem)
          obtain ⟨hτ, hext, honly, hinst⟩ :=
            matchPlaceFieldsScoped_sound V b d rel ps σ τ fs hσ hfs h
          refine ⟨hτ, hext, fun v hnot => honly v (by simpa [TreePat.vars] using hnot), ?_⟩
          simp [instScoped, hinst, hlayer]
        · cases h

  theorem matchPlaceFieldsScoped_sound [DecidableEq Var] [DecidableEq H]
      (V : Backing (termBindingSyntax H) B Node) (b : B) (d : Nat) :
      ∀ (rel : Nat) (ps : TreePatFields H Var) (σ τ : Subst Var (Nat × Place Node H))
        (fs : List (Nat × Place Node H)),
        SubstScopedWF V b d σ → (∀ kc ∈ fs, kc.2.WF (d + rel + kc.1)) →
        matchPlaceFieldsScoped V b d rel ps σ fs = some τ →
        SubstScopedWF V b d τ ∧ Extends σ τ ∧ (∀ v, v ∉ ps.vars → τ v = σ v) ∧
          instFieldsScoped rel (denoteScopedSubst V b d τ) ps = some (denoteFields V b (d + rel) fs)
    | _, .nil, σ, τ, [], hσ, _, h => by
      simp only [matchPlaceFieldsScoped, Option.some.injEq] at h
      subst h
      exact ⟨hσ, Extends.refl _, fun _ _ => rfl, rfl⟩
    | _, .nil, _, _, _ :: _, _, _, h => by simp [matchPlaceFieldsScoped] at h
    | _, .cons _ _ _, _, _, [], _, _, h => by simp [matchPlaceFieldsScoped] at h
    | rel, .cons k pat rest, σ, τ, (k', child) :: fs, hσ, hfs, h => by
      simp only [matchPlaceFieldsScoped] at h
      split at h
      · rename_i hk
        subst hk
        have hchild : child.WF (d + (rel + k)) := by
          simpa [Nat.add_assoc] using hfs (k, child) List.mem_cons_self
        cases h1 : matchPlaceScoped V b d (rel + k) pat σ child with
        | none => rw [h1] at h; cases h
        | some σ' =>
          rw [h1, Option.bind_some] at h
          obtain ⟨hσ', g1, o1, i1⟩ :=
            matchPlaceScoped_sound V b d (rel + k) pat σ σ' child hσ hchild h1
          obtain ⟨hτ, g2, o2, i2⟩ :=
            matchPlaceFieldsScoped_sound V b d rel rest σ' τ fs hσ'
              (fun kc hmem => hfs kc (List.mem_cons_of_mem _ hmem)) h
          have g2' : Extends (denoteScopedSubst V b d σ') (denoteScopedSubst V b d τ) := by
            intro v x hx
            simp only [denoteScopedSubst, Option.map_eq_some_iff] at hx ⊢
            obtain ⟨rp, hrp, rfl⟩ := hx
            exact ⟨rp, g2 v rp hrp, rfl⟩
          refine ⟨hτ, g1.trans g2, fun v hnot => ?_, ?_⟩
          · simp only [TreePatFields.vars, Finset.mem_union, not_or] at hnot
            rw [o2 v hnot.2, o1 v hnot.1]
          · simp only [instFieldsScoped, denoteFields]
            rw [instScoped_extends i1 g2', i2, Nat.add_assoc]
      · cases h

end

mutual

  /-- **Completeness of `matchPlaceScoped`**: any root-level substitution `τT`
  extending `denoteScopedSubst V b d σ`, binding only `pat.vars`, and
  capture-avoidingly instantiating `pat` to `denoteAt V b (d + rel) p` is
  recovered (up to denotation) by `matchPlaceScoped`. -/
  theorem matchPlaceScoped_complete [DecidableEq Var] [DecidableEq H]
      (V : Backing (termBindingSyntax H) B Node) (b : B) (d : Nat) :
      ∀ (rel : Nat) (pat : TreePat H Var) (σ : Subst Var (Nat × Place Node H))
        (τT : Subst Var (Term H)) (p : Place Node H),
        SubstScopedWF V b d σ → p.WF (d + rel) →
        Extends (denoteScopedSubst V b d σ) τT →
        (∀ v, v ∉ pat.vars → τT v = denoteScopedSubst V b d σ v) →
        instScoped rel τT pat = some (denoteAt V b (d + rel) p) →
        ∃ τ, matchPlaceScoped V b d rel pat σ p = some τ ∧
          denoteScopedSubst V b d τ = τT
    | rel, .mvar v, σ, τT, p, hσ, hp, hext, honly, hinst => by
      simp only [instScoped, Option.map_eq_some_iff] at hinst
      obtain ⟨t₀, ht₀, hlift⟩ := hinst
      have hnf : noFreeBelow V b (d + rel) rel p = true :=
        (noFreeBelow_iff V b hp).mpr ((termNoFreeBelow_iff_exists_lift rel _).mpr ⟨t₀, hlift⟩)
      have hlow : lowerTerm 0 rel (denoteAt V b (d + rel) p) = t₀ := by
        rw [← hlift, lowerTerm_lift]
      simp only [matchPlaceScoped, ite_eq_left hnf]
      cases hv : σ v with
      | some rq =>
        obtain ⟨rel', q⟩ := rq
        obtain ⟨hqwf, hqnf⟩ := hσ v rel' q hv
        have hdv : denoteScopedSubst V b d σ v =
            some (lowerTerm 0 rel' (denoteAt V b (d + rel') q)) := by
          simp [denoteScopedSubst, hv]
        have htv := hext v _ hdv
        rw [ht₀] at htv
        have heq_low : lowerTerm 0 rel' (denoteAt V b (d + rel') q) =
            lowerTerm 0 rel (denoteAt V b (d + rel) p) := by
          rw [hlow]
          exact Option.some.inj htv.symm
        have hcheck := (eqPlaceAt_crossDepth_iff V b d rel' rel hqwf hqnf hp hnf).mpr heq_low
        dsimp only
        rw [ite_eq_left hcheck]
        refine ⟨σ, rfl, ?_⟩
        funext w
        by_cases hw : w = v
        · subst hw; rw [hdv, ht₀, Option.some.inj htv.symm]
        · exact (honly w (by simp [TreePat.vars, hw])).symm
      | none =>
        refine ⟨Function.update σ v (some (rel, p)), rfl, ?_⟩
        funext w
        by_cases hw : w = v
        · subst hw; simp [denoteScopedSubst_update, hlow, ht₀]
        · rw [denoteScopedSubst_update, Function.update_of_ne hw]
          exact (honly w (by simp [TreePat.vars, hw])).symm
    | rel, .idx n, σ, τT, p, _, hp, _, honly, hinst => by
      simp only [instScoped, Option.some.injEq] at hinst
      have hlayer := openLayer_denoteAt_term V b (d + rel) hp
      simp only [matchPlaceScoped]
      cases ho : openLayer V b (d + rel) p with
      | bvar m =>
        simp only [ho] at hlayer
        rw [hlayer] at hinst
        cases hinst
        simp only [ite_true]
        refine ⟨σ, rfl, ?_⟩
        funext w
        exact (honly w (by simp [TreePat.vars])).symm
      | op _ _ =>
        simp only [ho] at hlayer
        rw [hlayer] at hinst
        cases hinst
    | rel, .node hd ps, σ, τT, p, hσ, hp, hext, honly, hinst => by
      simp only [instScoped, Option.map_eq_some_iff] at hinst
      obtain ⟨fsT, hfsT, hpeq⟩ := hinst
      have hlayer := openLayer_denoteAt_term V b (d + rel) hp
      simp only [matchPlaceScoped]
      cases ho : openLayer V b (d + rel) p with
      | bvar _ =>
        simp only [ho] at hlayer
        rw [hlayer] at hpeq
        cases hpeq
      | op hd' fs =>
        simp only [ho] at hlayer
        rw [hlayer] at hpeq
        cases hpeq
        simp only [ite_true]
        have hfs : ∀ kc ∈ fs, kc.2.WF (d + rel + kc.1) := fun kc hmem =>
          openLayer_wf V b (d + rel) hp kc (by rw [ho]; exact hmem)
        exact matchPlaceFieldsScoped_complete V b d rel ps σ τT fs hσ hfs hext
          (fun v hnot => honly v (by simpa [TreePat.vars] using hnot)) hfsT

  theorem matchPlaceFieldsScoped_complete [DecidableEq Var] [DecidableEq H]
      (V : Backing (termBindingSyntax H) B Node) (b : B) (d : Nat) :
      ∀ (rel : Nat) (ps : TreePatFields H Var) (σ : Subst Var (Nat × Place Node H))
        (τT : Subst Var (Term H)) (fs : List (Nat × Place Node H)),
        SubstScopedWF V b d σ → (∀ kc ∈ fs, kc.2.WF (d + rel + kc.1)) →
        Extends (denoteScopedSubst V b d σ) τT →
        (∀ v, v ∉ ps.vars → τT v = denoteScopedSubst V b d σ v) →
        instFieldsScoped rel τT ps = some (denoteFields V b (d + rel) fs) →
        ∃ τ, matchPlaceFieldsScoped V b d rel ps σ fs = some τ ∧
          denoteScopedSubst V b d τ = τT
    | _, .nil, σ, τT, [], _, _, _, honly, _ => by
      refine ⟨σ, rfl, ?_⟩
      funext w
      exact (honly w (by simp [TreePatFields.vars])).symm
    | _, .nil, _, _, _ :: _, _, _, _, _, hinst => by
      simp [instFieldsScoped, denoteFields] at hinst
    | rel, .cons k pat rest, _, τT, [], _, _, _, _, hinst => by
      simp only [instFieldsScoped, denoteFields] at hinst
      cases h1 : instScoped (rel + k) τT pat <;> cases h2 : instFieldsScoped rel τT rest <;>
        simp [h1, h2] at hinst
    | rel, .cons k pat rest, σ, τT, (k', child) :: fs, hσ, hfs, hext, honly, hinst => by
      simp only [instFieldsScoped, denoteFields] at hinst
      cases hp : instScoped (rel + k) τT pat with
      | none => rw [hp] at hinst; cases hinst
      | some t =>
        cases hr : instFieldsScoped rel τT rest with
        | none => rw [hp, hr] at hinst; cases hinst
        | some ts =>
          rw [hp, hr] at hinst
          cases hinst
          let σT : Subst Var (Term H) :=
            fun w => if w ∈ pat.vars then τT w else denoteScopedSubst V b d σ w
          have hchild : child.WF (d + (rel + k)) := by
            simpa [Nat.add_assoc] using hfs (k, child) List.mem_cons_self
          have hp' : instScoped (rel + k) σT pat = some (denoteAt V b (d + (rel + k)) child) := by
            rw [Nat.add_assoc] at hp
            rw [← hp]
            exact instScoped_local (rel + k) σT τT pat fun w hw => by simp [σT, hw]
          obtain ⟨σ', hσ'_eq, hσ'_den⟩ :=
            matchPlaceScoped_complete V b d (rel + k) pat σ σT child hσ hchild
              (fun w a ha => by
                simp only [σT]
                split_ifs
                · exact hext w a ha
                · exact ha)
              (fun w hnot => by simp [σT, hnot])
              hp'
          have hσ'_wf := (matchPlaceScoped_sound V b d (rel + k) pat σ σ' child hσ hchild hσ'_eq).1
          simp only [matchPlaceFieldsScoped, ite_true, hσ'_eq, Option.bind_some]
          refine matchPlaceFieldsScoped_complete V b d rel rest σ' τT fs hσ'_wf
            (fun kc hmem => hfs kc (List.mem_cons_of_mem _ hmem)) ?_ ?_ hr
          · intro w a ha
            rw [hσ'_den] at ha
            simp only [σT] at ha
            split_ifs at ha
            · exact ha
            · exact hext w a ha
          · intro w hnot
            rw [hσ'_den]
            simp only [σT]
            split_ifs with hw
            · rfl
            · exact honly w (by simp [TreePatFields.vars, hw, hnot])

end

end ScopeCheck

/-! ## 4. Zero-materialization cancellation-modulo matching (`matchPlaceModulo`) -/

section CancelModulo

variable {H T B Node Var : Type} {S : BindingSyntax H T}

/-- Specification of unary 0-binder cancellation laws `q(d(x)) = x`. -/
structure CancelSpec (H : Type) where
  pairs : List (H × H)
  deriving DecidableEq, Repr

/-- Confluence condition (`Apart`, matching `ConstructorLaws.Laws.Apart`):
if `q₁` cancels `d₁` and `d₁` cancels `d₂`, then `d₂ = q₁`. -/
def CancelSpec.Apart (C : CancelSpec H) : Prop :=
  ∀ p₁ ∈ C.pairs, ∀ p₂ ∈ C.pairs, p₁.2 = p₂.1 → p₂.2 = p₁.1

/-- Every head in `C.pairs` is valid as a unary 0-binder operator in `S`. -/
def CancelSpec.ValidFor (S : BindingSyntax H T) (C : CancelSpec H) : Prop :=
  ∀ pr ∈ C.pairs, S.validShape pr.1 [0] ∧ S.validShape pr.2 [0]

theorem CancelSpec.validFor_term (C : CancelSpec H) :
    C.ValidFor (termBindingSyntax H) :=
  fun _ _ => ⟨trivial, trivial⟩

/-! ### Term-level canonicalization and equational congruence -/

/-- Apply a unary cancellation law at the root of a `Term H` if applicable. -/
def cancelTerm [DecidableEq H] (C : CancelSpec H) (h : H) : Fields H → Term H
  | .cons 0 (.node h' (.cons 0 x .nil)) .nil =>
    if (h, h') ∈ C.pairs then x
    else .node h (.cons 0 (.node h' (.cons 0 x .nil)) .nil)
  | fs => .node h fs

mutual
  /-- Bottom-up canonical form of a `Term H` modulo `C`. -/
  def canonTerm [DecidableEq H] (C : CancelSpec H) : Term H → Term H
    | .idx i => .idx i
    | .node h fs => cancelTerm C h (canonFields C fs)

  def canonFields [DecidableEq H] (C : CancelSpec H) : Fields H → Fields H
    | .nil => .nil
    | .cons k t rest => .cons k (canonTerm C t) (canonFields C rest)
end

theorem cancelTerm_cases [DecidableEq H] (C : CancelSpec H) (h : H) (fs : Fields H) :
    (∃ h' x, fs = .cons 0 (.node h' (.cons 0 x .nil)) .nil ∧
      (h, h') ∈ C.pairs ∧ cancelTerm C h fs = x) ∨
    cancelTerm C h fs = .node h fs := by
  cases fs with
  | nil => exact Or.inr rfl
  | cons k t rest =>
    cases k with
    | succ _ => exact Or.inr rfl
    | zero =>
      cases rest with
      | cons _ _ _ => exact Or.inr (by simp [cancelTerm])
      | nil =>
        cases t with
        | idx _ => exact Or.inr (by simp [cancelTerm])
        | node h' inner =>
          cases inner with
          | nil => exact Or.inr (by simp [cancelTerm])
          | cons k' x rest' =>
            cases k' with
            | succ _ => exact Or.inr (by simp [cancelTerm])
            | zero =>
              cases rest' with
              | cons _ _ _ => exact Or.inr (by simp [cancelTerm])
              | nil =>
                simp only [cancelTerm]
                by_cases hm : (h, h') ∈ C.pairs
                · exact Or.inl ⟨h', x, rfl, hm, by simp [hm]⟩
                · exact Or.inr (by simp [hm])

mutual
  /-- A `Term H` in canonical form: no root or subterm triggers a cancellation. -/
  inductive SettledTerm [DecidableEq H] (C : CancelSpec H) : Term H → Prop where
    | idx (i : Nat) : SettledTerm C (.idx i)
    | node (h : H) {fs : Fields H} (hfs : SettledFields C fs)
        (hfree : cancelTerm C h fs = .node h fs) : SettledTerm C (.node h fs)

  inductive SettledFields [DecidableEq H] (C : CancelSpec H) : Fields H → Prop where
    | nil : SettledFields C .nil
    | cons (k : Nat) {t : Term H} {rest : Fields H}
        (ht : SettledTerm C t) (hrest : SettledFields C rest) :
        SettledFields C (.cons k t rest)
end

mutual
  theorem settled_canonTerm [DecidableEq H] (C : CancelSpec H) :
      ∀ t : Term H, SettledTerm C (canonTerm C t)
    | .idx i => .idx i
    | .node h fs => by
      simp only [canonTerm]
      have hfs := settled_canonFields C fs
      rcases cancelTerm_cases C h (canonFields C fs) with ⟨h', x, hshape, _, hres⟩ | hres
      · rw [hres]
        rw [hshape] at hfs
        cases hfs with
        | cons _ ht _ =>
          cases ht with
          | node _ hinner _ =>
            cases hinner with
            | cons _ hx _ => exact hx
      · rw [hres]
        exact .node h hfs hres

  theorem settled_canonFields [DecidableEq H] (C : CancelSpec H) :
      ∀ fs : Fields H, SettledFields C (canonFields C fs)
    | .nil => .nil
    | .cons k t rest => .cons k (settled_canonTerm C t) (settled_canonFields C rest)
end

mutual
  theorem SettledTerm.canonTerm_eq [DecidableEq H] {C : CancelSpec H} :
      ∀ {t : Term H}, SettledTerm C t → canonTerm C t = t
    | _, .idx _ => rfl
    | _, .node h hfs hfree => by
      simp only [canonTerm, hfs.canonFields_eq, hfree]

  theorem SettledFields.canonFields_eq [DecidableEq H] {C : CancelSpec H} :
      ∀ {fs : Fields H}, SettledFields C fs → canonFields C fs = fs
    | _, .nil => rfl
    | _, .cons _ ht hrest => by
      simp only [canonFields, ht.canonTerm_eq, hrest.canonFields_eq]
end

@[simp] theorem canonTerm_idemp [DecidableEq H] (C : CancelSpec H) (t : Term H) :
    canonTerm C (canonTerm C t) = canonTerm C t :=
  (settled_canonTerm C t).canonTerm_eq

@[simp] theorem canonFields_idemp [DecidableEq H] (C : CancelSpec H) (fs : Fields H) :
    canonFields C (canonFields C fs) = canonFields C fs :=
  (settled_canonFields C fs).canonFields_eq

mutual
  /-- One cancellation step `q(d(x)) → x` anywhere inside a `Term H`. -/
  inductive CancelStep (C : CancelSpec H) : Term H → Term H → Prop where
    | cancel {q d : H} {x : Term H} (hmem : (q, d) ∈ C.pairs) :
        CancelStep C (.node q (.cons 0 (.node d (.cons 0 x .nil)) .nil)) x
    | node (h : H) {fs fs' : Fields H} (hstep : CancelFieldsStep C fs fs') :
        CancelStep C (.node h fs) (.node h fs')

  inductive CancelFieldsStep (C : CancelSpec H) : Fields H → Fields H → Prop where
    | head (k : Nat) {t t' : Term H} (rest : Fields H) (hstep : CancelStep C t t') :
        CancelFieldsStep C (.cons k t rest) (.cons k t' rest)
    | tail (k : Nat) (t : Term H) {rest rest' : Fields H} (hstep : CancelFieldsStep C rest rest') :
        CancelFieldsStep C (.cons k t rest) (.cons k t rest')
end

/-- Multi-step cancellation reduction. -/
abbrev CancelSteps (C : CancelSpec H) : Term H → Term H → Prop :=
  Relation.ReflTransGen (CancelStep C)

/-- Symmetric-transitive equational closure generated by `q(d(x)) = x`. -/
abbrev CancelEquiv (C : CancelSpec H) : Term H → Term H → Prop :=
  Relation.EqvGen (CancelStep C)

mutual
  theorem CancelStep.canonTerm_eq [DecidableEq H] {C : CancelSpec H} (hapart : C.Apart) :
      ∀ {s t : Term H}, CancelStep C s t → canonTerm C s = canonTerm C t
    | _, _, .cancel (q := q) (d := d) (x := x) hmem => by
      simp only [canonTerm, canonFields]
      have hsettled := settled_canonTerm C x
      rcases cancelTerm_cases C d (.cons 0 (canonTerm C x) .nil) with
        ⟨d', y, hshape, hmem2, hres⟩ | hres
      · have hq : d' = q := hapart (q, d) hmem (d, d') hmem2 rfl
        subst hq
        rw [hres]
        have hx : canonTerm C x = .node d' (.cons 0 y .nil) := by
          injection hshape
        rw [hx] at hsettled ⊢
        cases hsettled with
        | node _ _ hfree => exact hfree
      · rw [hres]
        simp [cancelTerm, hmem]
    | _, _, .node h hstep => by
      simp only [canonTerm, CancelFieldsStep.canonFields_eq hapart hstep]

  theorem CancelFieldsStep.canonFields_eq [DecidableEq H] {C : CancelSpec H} (hapart : C.Apart) :
      ∀ {fs fs' : Fields H}, CancelFieldsStep C fs fs' → canonFields C fs = canonFields C fs'
    | _, _, .head k rest hstep => by
      simp only [canonFields, CancelStep.canonTerm_eq hapart hstep]
    | _, _, .tail k t hstep => by
      simp only [canonFields, CancelFieldsStep.canonFields_eq hapart hstep]
end

theorem CancelSteps.lift_node {C : CancelSpec H} (h : H) {fs fs' : Fields H}
    (hsteps : Relation.ReflTransGen (CancelFieldsStep C) fs fs') :
    CancelSteps C (.node h fs) (.node h fs') := by
  induction hsteps with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (.node h step)

theorem CancelSteps.lift_fields_head {C : CancelSpec H} (k : Nat) (rest : Fields H)
    {t t' : Term H} (hsteps : CancelSteps C t t') :
    Relation.ReflTransGen (CancelFieldsStep C) (.cons k t rest) (.cons k t' rest) := by
  induction hsteps with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (.head k rest step)

theorem CancelSteps.lift_fields_tail {C : CancelSpec H} (k : Nat) (t : Term H)
    {rest rest' : Fields H} (hsteps : Relation.ReflTransGen (CancelFieldsStep C) rest rest') :
    Relation.ReflTransGen (CancelFieldsStep C) (.cons k t rest) (.cons k t rest') := by
  induction hsteps with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (.tail k t step)

mutual
  theorem to_canonTerm [DecidableEq H] (C : CancelSpec H) :
      ∀ t : Term H, CancelSteps C t (canonTerm C t)
    | .idx _ => .refl
    | .node h fs => by
      simp only [canonTerm]
      have h1 := CancelSteps.lift_node h (to_canonFields C fs)
      rcases cancelTerm_cases C h (canonFields C fs) with ⟨h', x, hshape, hmem, hres⟩ | hres
      · rw [hres]
        rw [hshape] at h1
        exact h1.tail (.cancel hmem)
      · rw [hres]
        exact h1

  theorem to_canonFields [DecidableEq H] (C : CancelSpec H) :
      ∀ fs : Fields H, Relation.ReflTransGen (CancelFieldsStep C) fs (canonFields C fs)
    | .nil => .refl
    | .cons k t rest =>
      (CancelSteps.lift_fields_head k rest (to_canonTerm C t)).trans
        (CancelSteps.lift_fields_tail k (canonTerm C t) (to_canonFields C rest))
end

theorem cancelSteps_to_equiv {C : CancelSpec H} {s t : Term H} (h : CancelSteps C s t) :
    CancelEquiv C s t := by
  induction h with
  | refl => exact .refl _
  | tail _ step ih => exact .trans _ _ _ ih (.rel _ _ step)

/-- **Church-Rosser characterization**: under `C.Apart`, equational equivalence
modulo `q(d(x)) = x` coincides exactly with equality of canonical forms. -/
theorem cancelEquiv_iff_canonTerm_eq [DecidableEq H] {C : CancelSpec H} (hapart : C.Apart)
    (s t : Term H) : CancelEquiv C s t ↔ canonTerm C s = canonTerm C t := by
  constructor
  · intro heq
    induction heq with
    | rel _ _ hstep => exact hstep.canonTerm_eq hapart
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · intro hcan
    have hs := cancelSteps_to_equiv (to_canonTerm C s)
    have ht := cancelSteps_to_equiv (to_canonTerm C t)
    rw [hcan] at hs
    exact .trans _ _ _ hs (.symm _ _ ht)

mutual
  /-- Canonicalization is a congruence for `TreePat.inst`. -/
  theorem canonTerm_inst_congr [DecidableEq H] [DecidableEq Var] (C : CancelSpec H)
      (σ τ : Subst Var (Term H)) (pat : TreePat H Var)
      (hrel : ∀ v ∈ pat.vars, Option.Rel (fun s t => canonTerm C s = canonTerm C t) (σ v) (τ v)) :
      Option.Rel (fun s t => canonTerm C s = canonTerm C t) (pat.inst σ) (pat.inst τ) := by
    cases pat with
    | mvar v => exact hrel v (by simp [TreePat.vars])
    | idx n => exact Option.Rel.some rfl
    | node hd fs =>
      simp only [TreePat.inst]
      have hfs := canonFields_inst_congr C σ τ fs hrel
      cases h1 : fs.inst σ <;> cases h2 : fs.inst τ <;> rw [h1, h2] at hfs
      · exact Option.Rel.none
      · cases hfs
      · cases hfs
      · cases hfs with
        | some heq =>
          exact Option.Rel.some (by simp only [canonTerm, heq])

  theorem canonFields_inst_congr [DecidableEq H] [DecidableEq Var] (C : CancelSpec H)
      (σ τ : Subst Var (Term H)) (fs : TreePatFields H Var)
      (hrel : ∀ v ∈ fs.vars, Option.Rel (fun s t => canonTerm C s = canonTerm C t) (σ v) (τ v)) :
      Option.Rel (fun a b => canonFields C a = canonFields C b) (fs.inst σ) (fs.inst τ) := by
    cases fs with
    | nil => exact Option.Rel.some rfl
    | cons k p rest =>
      simp only [TreePatFields.inst]
      have hp := canonTerm_inst_congr C σ τ p
        (fun v hv => hrel v (by simp [TreePatFields.vars, hv]))
      have hr := canonFields_inst_congr C σ τ rest
        (fun v hv => hrel v (by simp [TreePatFields.vars, hv]))
      cases e1 : p.inst σ <;> cases e2 : p.inst τ <;> rw [e1, e2] at hp
      · exact Option.Rel.none
      · cases hp
      · cases hp
      · cases hp with
        | some hpeq =>
          cases f1 : rest.inst σ <;> cases f2 : rest.inst τ <;> rw [f1, f2] at hr
          · exact Option.Rel.none
          · cases hr
          · cases hr
          · cases hr with
            | some hreq =>
              exact Option.Rel.some (by simp only [canonFields, hpeq, hreq])
end

/-! ### Lazy canonical layer opening (`openCanonicalLayer`) and modulo equality -/

/-- Auxiliary subtype-carrying `openCanonicalLayer` that tracks strict
`placeHeight` decrease on all exposed children to justify recursive peeling. -/
def openCanonicalLayerP [DecidableEq H] (V : Backing S B Node) (b : B)
    (C : CancelSpec H) (d : Nat) (p : Place Node H) :
    { nf : NodeForm H (Place Node H) // ∀ kc ∈ nf.fields, placeHeight V b kc.2 < placeHeight V b p } :=
  match h₁ : openLayer V b d p with
  | .bvar i => ⟨.bvar i, fun _ hm => by simp [NodeForm.fields] at hm⟩
  | .op hd [(0, c)] =>
    if C.pairs.any (fun pr => decide (pr.1 = hd)) then
      have hc : placeHeight V b c < placeHeight V b p :=
        openLayer_height_lt V b d p (0, c) (by rw [h₁]; simp [NodeForm.fields])
      let r₂ := openCanonicalLayerP V b C d c
      match h₂ : r₂.1 with
      | .op hd' [(0, x)] =>
        if (hd, hd') ∈ C.pairs then
          have hx : placeHeight V b x < placeHeight V b c :=
            r₂.2 (0, x) (by rw [h₂]; simp [NodeForm.fields])
          have hxp : placeHeight V b x < placeHeight V b p := Nat.lt_trans hx hc
          let r₃ := openCanonicalLayerP V b C d x
          ⟨r₃.1, fun kc hmem => Nat.lt_trans (r₃.2 kc hmem) hxp⟩
        else
          ⟨.op hd [(0, c)], fun kc hmem => by
            simp only [NodeForm.fields, List.mem_singleton] at hmem
            subst hmem; exact hc⟩
      | _ =>
        ⟨.op hd [(0, c)], fun kc hmem => by
          simp only [NodeForm.fields, List.mem_singleton] at hmem
          subst hmem; exact hc⟩
    else
      ⟨.op hd [(0, c)], fun kc hmem =>
        openLayer_height_lt V b d p kc (by rw [h₁]; exact hmem)⟩
  | .op hd fs =>
    ⟨.op hd fs, fun kc hmem =>
      openLayer_height_lt V b d p kc (by rw [h₁]; exact hmem)⟩
termination_by placeHeight V b p

/-- Lazily expose the canonical root layer of `p` at depth `d`, peeling
canceling pairs `q(d(x)) ↦ x` via `openLayer` without allocating or rewriting
subtrees. -/
def openCanonicalLayer [DecidableEq H] (V : Backing S B Node) (b : B)
    (C : CancelSpec H) (d : Nat) (p : Place Node H) : NodeForm H (Place Node H) :=
  (openCanonicalLayerP V b C d p).1

theorem openCanonicalLayer_height_lt [DecidableEq H] (V : Backing S B Node) (b : B)
    (C : CancelSpec H) (d : Nat) (p : Place Node H) :
    ∀ kc ∈ (openCanonicalLayer V b C d p).fields, placeHeight V b kc.2 < placeHeight V b p :=
  (openCanonicalLayerP V b C d p).2

theorem openCanonicalLayer_wf [DecidableEq H] (V : Backing S B Node) (b : B)
    (C : CancelSpec H) (d : Nat) {p : Place Node H} (hp : p.WF d) :
    ∀ kc ∈ (openCanonicalLayer V b C d p).fields, kc.2.WF (d + kc.1) := by
  induction hht : placeHeight V b p using Nat.strongRecOn generalizing p with
  | ind ht ih =>
    unfold openCanonicalLayer
    rw [openCanonicalLayerP]
    split
    · intro _ hm; simp [NodeForm.fields] at hm
    · rename_i hd c h₁
      have hfs_wf : ∀ kc ∈ ([(0, c)] : List (Nat × Place Node H)), kc.2.WF (d + kc.1) :=
        fun kc hmem => openLayer_wf V b d hp kc (by rw [h₁]; exact hmem)
      split
      · have hc_wf : c.WF d := by simpa using hfs_wf (0, c) List.mem_cons_self
        have hc_lt : placeHeight V b c < ht :=
          hht ▸ openLayer_height_lt V b d p (0, c) (by rw [h₁]; simp [NodeForm.fields])
        have hr₂_wf := ih _ hc_lt hc_wf rfl
        dsimp only
        split
        · rename_i hd' x h₂
          split
          · have hx_wf : x.WF d := by
              have := hr₂_wf (0, x) (by unfold openCanonicalLayer; rw [h₂]; simp [NodeForm.fields])
              simpa using this
            have hx_lt : placeHeight V b x < ht :=
              Nat.lt_trans ((openCanonicalLayerP V b C d c).2 (0, x) (by rw [h₂]; simp [NodeForm.fields])) hc_lt
            exact ih _ hx_lt hx_wf rfl
          · exact hfs_wf
        · exact hfs_wf
      · exact hfs_wf
    · rename_i hd fs hnot h₁
      exact fun kc hmem => openLayer_wf V b d hp kc (by rw [h₁]; exact hmem)

theorem openCanonicalLayer_wellShaped [DecidableEq H] (V : Backing S B Node) (b : B)
    (C : CancelSpec H) (d : Nat) {p : Place Node H} (hp : p.WellShaped S) :
    ∀ kc ∈ (openCanonicalLayer V b C d p).fields, kc.2.WellShaped S := by
  induction hht : placeHeight V b p using Nat.strongRecOn generalizing p with
  | ind ht ih =>
    unfold openCanonicalLayer
    rw [openCanonicalLayerP]
    split
    · intro _ hm; simp [NodeForm.fields] at hm
    · rename_i hd c h₁
      have hfs_sh : ∀ kc ∈ ([(0, c)] : List (Nat × Place Node H)), kc.2.WellShaped S :=
        fun kc hmem => openLayer_wellShaped V b d hp kc (by rw [h₁]; exact hmem)
      split
      · have hc_sh : c.WellShaped S := hfs_sh (0, c) List.mem_cons_self
        have hc_lt : placeHeight V b c < ht :=
          hht ▸ openLayer_height_lt V b d p (0, c) (by rw [h₁]; simp [NodeForm.fields])
        have hr₂_sh := ih _ hc_lt hc_sh rfl
        dsimp only
        split
        · rename_i hd' x h₂
          split
          · have hx_sh : x.WellShaped S :=
              hr₂_sh (0, x) (by unfold openCanonicalLayer; rw [h₂]; simp [NodeForm.fields])
            have hx_lt : placeHeight V b x < ht :=
              Nat.lt_trans ((openCanonicalLayerP V b C d c).2 (0, x) (by rw [h₂]; simp [NodeForm.fields])) hc_lt
            exact ih _ hx_lt hx_sh rfl
          · exact hfs_sh
        · exact hfs_sh
      · exact hfs_sh
    · rename_i hd fs hnot h₁
      exact fun kc hmem => openLayer_wellShaped V b d hp kc (by rw [h₁]; exact hmem)

/-- Helper to denote exposed fields through `canonTerm C`. -/
def denoteCanonFields [DecidableEq H] (V : Backing (termBindingSyntax H) B Node) (b : B)
    (C : CancelSpec H) (d : Nat) : List (Nat × Place Node H) → Fields H
  | [] => .nil
  | (k, c) :: rest => .cons k (canonTerm C (denoteAt V b (d + k) c)) (denoteCanonFields V b C d rest)

theorem canonFields_denoteFields [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) (C : CancelSpec H) (d : Nat) :
    ∀ fs : List (Nat × Place Node H),
      canonFields C (denoteFields V b d fs) = denoteCanonFields V b C d fs
  | [] => rfl
  | (_, _) :: rest => by
    simp [denoteFields, canonFields, denoteCanonFields, canonFields_denoteFields V b C d rest]

theorem fieldsToList_denoteCanonFields [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) (C : CancelSpec H) (d : Nat) :
    ∀ fs : List (Nat × Place Node H),
      fieldsToList (denoteCanonFields V b C d fs) =
        fs.map fun p => (p.1, canonTerm C (denoteAt V b (d + p.1) p.2))
  | [] => rfl
  | (_, _) :: rest => by
    simp [denoteCanonFields, fieldsToList, fieldsToList_denoteCanonFields V b C d rest]

/-- **Canonical layer soundness**: `openCanonicalLayer` exposes the exact root
layer of `canonTerm C (denoteAt V b d p)` without materializing subtrees. -/
theorem openCanonicalLayer_denoteAt [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) (C : CancelSpec H) (d : Nat)
    {p : Place Node H} (hp : p.WF d) :
    (openCanonicalLayer V b C d p).mapWithBinders
        (fun k c => canonTerm C (denoteAt V b (d + k) c)) =
      termSplit (canonTerm C (denoteAt V b d p)) := by
  induction hht : placeHeight V b p using Nat.strongRecOn generalizing p with
  | ind ht ih =>
    have hlayer := openLayer_denoteAt_term V b d hp
    unfold openCanonicalLayer
    rw [openCanonicalLayerP]
    split
    · rename_i i h₁
      simp only [h₁] at hlayer
      rw [hlayer]; rfl
    · rename_i hd c h₁
      simp only [h₁] at hlayer
      rw [hlayer]
      simp only [canonTerm, canonFields_denoteFields, denoteCanonFields, Nat.add_zero]
      have hc_wf : c.WF d := by
        simpa using openLayer_wf V b d hp (0, c) (by rw [h₁]; simp [NodeForm.fields])
      have hc_lt : placeHeight V b c < ht :=
        hht ▸ openLayer_height_lt V b d p (0, c) (by rw [h₁]; simp [NodeForm.fields])
      split
      · have ihc := ih _ hc_lt hc_wf rfl
        unfold openCanonicalLayer at ihc
        split
        · rename_i hd' x h₂
          rw [h₂] at ihc
          have hct : canonTerm C (denoteAt V b d c) =
              .node hd' (.cons 0 (canonTerm C (denoteAt V b d x)) .nil) := by
            apply (termBindingSyntax H).split_injective
            change termSplit (canonTerm C (denoteAt V b d c)) =
              termSplit (.node hd' (.cons 0 (canonTerm C (denoteAt V b d x)) .nil))
            rw [← ihc]
            simp [NodeForm.mapWithBinders, termSplit, fieldsToList]
          split
          · rename_i hpair
            rw [hct]
            simp only [cancelTerm, ite_eq_left hpair]
            have hx_wf : x.WF d := by
              have := openCanonicalLayer_wf V b C d hc_wf (0, x)
                (by unfold openCanonicalLayer; rw [h₂]; simp [NodeForm.fields])
              simpa using this
            have hx_lt : placeHeight V b x < ht :=
              Nat.lt_trans ((openCanonicalLayerP V b C d c).2 (0, x)
                (by rw [h₂]; simp [NodeForm.fields])) hc_lt
            exact ih _ hx_lt hx_wf rfl
          · rename_i hpair
            rw [hct]
            simp [cancelTerm, hpair, NodeForm.mapWithBinders, termSplit, fieldsToList, hct]
        · rename_i hnot
          have hnot_shape : ∀ hd' x, canonTerm C (denoteAt V b d c) ≠ .node hd' (.cons 0 x .nil) := by
            intro hd' x hct
            rw [hct] at ihc
            cases h2 : (openCanonicalLayerP V b C d c).1 with
            | bvar _ => rw [h2] at ihc; simp [NodeForm.mapWithBinders, termSplit] at ihc
            | op hd₂ fs₂ =>
              rw [h2] at ihc
              simp only [NodeForm.mapWithBinders, termSplit, fieldsToList, NodeForm.op.injEq] at ihc
              obtain ⟨rfl, hmap⟩ := ihc
              cases fs₂ with
              | nil => cases hmap
              | cons kc rest =>
                cases kc with
                | mk k₂ y =>
                  cases rest with
                  | cons _ _ => simp at hmap
                  | nil =>
                    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq,
                      and_true] at hmap
                    obtain ⟨rfl, _⟩ := hmap
                    exact hnot hd₂ y h2
          rcases cancelTerm_cases C hd (.cons 0 (canonTerm C (denoteAt V b d c)) .nil) with
            ⟨hd', x, hsh, _, _⟩ | hres
          · exact False.elim (hnot_shape hd' x (by injection hsh))
          · rw [hres]
            simp [NodeForm.mapWithBinders, termSplit, fieldsToList]
      · rename_i hany
        have hnone : ∀ hd', (hd, hd') ∉ C.pairs := by
          intro hd' hmem
          exact hany (List.any_eq_true.mpr ⟨(hd, hd'), hmem, by simp⟩)
        rcases cancelTerm_cases C hd (.cons 0 (canonTerm C (denoteAt V b d c)) .nil) with
          ⟨hd', x, _, hmem, _⟩ | hres
        · exact False.elim (hnone hd' hmem)
        · rw [hres]
          simp [NodeForm.mapWithBinders, termSplit, fieldsToList]
    · rename_i hd fs hnot h₁
      simp only [h₁] at hlayer
      rw [hlayer]
      simp only [canonTerm, canonFields_denoteFields]
      have hnot_unary : ∀ c, fs ≠ [(0, c)] := fun c heq => hnot c heq
      rcases cancelTerm_cases C hd (denoteCanonFields V b C d fs) with
        ⟨hd', x, hsh, _, _⟩ | hres
      · cases fs with
        | nil => simp [denoteCanonFields] at hsh
        | cons kc rest =>
          cases kc with
          | mk k c =>
            cases rest with
            | cons _ _ => simp [denoteCanonFields] at hsh
            | nil =>
              simp only [denoteCanonFields, Fields.cons.injEq] at hsh
              exact False.elim (hnot_unary c (by rw [hsh.1]))
      · rw [hres]
        simp [NodeForm.mapWithBinders, termSplit, fieldsToList_denoteCanonFields]

theorem openCanonicalLayer_denoteAt_term [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) (C : CancelSpec H) (d : Nat)
    {p : Place Node H} (hp : p.WF d) :
    match openCanonicalLayer V b C d p with
    | .bvar m => canonTerm C (denoteAt V b d p) = .idx m
    | .op hd fs => canonTerm C (denoteAt V b d p) = .node hd (denoteCanonFields V b C d fs) := by
  have hs := openCanonicalLayer_denoteAt V b C d hp
  cases ho : openCanonicalLayer V b C d p with
  | bvar m =>
    rw [ho] at hs
    exact (termBindingSyntax H).split_injective hs.symm
  | op hd fs =>
    rw [ho] at hs
    apply (termBindingSyntax H).split_injective
    change termSplit (canonTerm C (denoteAt V b d p)) =
      .op hd (fieldsToList (denoteCanonFields V b C d fs))
    rw [fieldsToList_denoteCanonFields]
    exact hs.symm

/-- Zero-materialization equality of `Place`s modulo cancellation `C`. -/
def eqCanonicalPlaceAt [DecidableEq H] (V : Backing S B Node) (b : B) (C : CancelSpec H)
    (d₁ : Nat) (p₁ : Place Node H) (d₂ : Nat) (p₂ : Place Node H) : Bool :=
  match h₁ : openCanonicalLayer V b C d₁ p₁, openCanonicalLayer V b C d₂ p₂ with
  | .bvar i₁, .bvar i₂ => i₁ == i₂
  | .op hd₁ fs₁, .op hd₂ fs₂ =>
    decide (hd₁ = hd₂) &&
      eqFieldListP
        (fun kc => placeHeight V b kc.2 < placeHeight V b p₁)
        (fun kc _ c₂ => eqCanonicalPlaceAt V b C (d₁ + kc.1) kc.2 (d₂ + kc.1) c₂)
        fs₁
        (fun kc hmem => openCanonicalLayer_height_lt V b C d₁ p₁ kc (by rw [h₁]; exact hmem))
        fs₂
  | _, _ => false
termination_by placeHeight V b p₁

private theorem list_map_eq_iff_forall₂' {α β : Type} (f g : α → β) :
    ∀ (xs ys : List α),
      xs.map f = ys.map g ↔ List.Forall₂ (fun x y => f x = g y) xs ys
  | [], [] => by simp
  | [], _ :: _ => by simp only [List.map_nil, List.map_cons, reduceCtorEq, false_iff]; intro h; cases h
  | _ :: _, [] => by simp only [List.map_nil, List.map_cons, reduceCtorEq, false_iff]; intro h; cases h
  | x :: xs, y :: ys => by simp [list_map_eq_iff_forall₂' f g xs ys]

/-- **Correctness of `eqCanonicalPlaceAt`**: decides equality of canonical
forms without materializing any term of `Term H`. -/
theorem eqCanonicalPlaceAt_iff [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) (C : CancelSpec H)
    {d₁ d₂ : Nat} {p₁ p₂ : Place Node H} (hwf₁ : p₁.WF d₁) (hwf₂ : p₂.WF d₂) :
    eqCanonicalPlaceAt V b C d₁ p₁ d₂ p₂ = true ↔
      canonTerm C (denoteAt V b d₁ p₁) = canonTerm C (denoteAt V b d₂ p₂) := by
  induction hht : placeHeight V b p₁ using Nat.strongRecOn generalizing d₁ p₁ d₂ p₂ with
  | ind ht ih =>
    rw [eqCanonicalPlaceAt]
    have hs₁ := openCanonicalLayer_denoteAt V b C d₁ hwf₁
    have hs₂ := openCanonicalLayer_denoteAt V b C d₂ hwf₂
    have heq : canonTerm C (denoteAt V b d₁ p₁) = canonTerm C (denoteAt V b d₂ p₂) ↔
        (openCanonicalLayer V b C d₁ p₁).mapWithBinders
          (fun k c => canonTerm C (denoteAt V b (d₁ + k) c)) =
        (openCanonicalLayer V b C d₂ p₂).mapWithBinders
          (fun k c => canonTerm C (denoteAt V b (d₂ + k) c)) := by
      rw [hs₁, hs₂]
      exact ⟨congrArg termSplit, fun h => (termBindingSyntax H).split_injective h⟩
    rw [heq]
    split
    · rename_i i₁ i₂ hl₁ hl₂
      rw [hl₁, hl₂]
      simp [NodeForm.mapWithBinders]
    · rename_i hd₁ fs₁ hd₂ fs₂ hl₁ hl₂
      conv_rhs => rw [hl₁, hl₂]
      simp only [Bool.and_eq_true, decide_eq_true_eq, NodeForm.mapWithBinders, NodeForm.op.injEq]
      refine and_congr_right fun _ => ?_
      have hwf_fs₁ : ∀ kc ∈ fs₁, kc.2.WF (d₁ + kc.1) := fun kc hmem =>
        openCanonicalLayer_wf V b C d₁ hwf₁ kc (by rw [hl₁]; exact hmem)
      have hwf_fs₂ : ∀ kc ∈ fs₂, kc.2.WF (d₂ + kc.1) := fun kc hmem =>
        openCanonicalLayer_wf V b C d₂ hwf₂ kc (by rw [hl₂]; exact hmem)
      have hstep :=
        eqFieldListP_iff
          (P := fun kc => placeHeight V b kc.2 < placeHeight V b p₁)
          (eqChild := fun kc _ c₂ => eqCanonicalPlaceAt V b C (d₁ + kc.1) kc.2 (d₂ + kc.1) c₂)
          (R := fun k c₁ c₂ => eqCanonicalPlaceAt V b C (d₁ + k) c₁ (d₂ + k) c₂ = true)
          (fun _ _ _ => Iff.rfl) fs₁
          (fun kc hmem => openCanonicalLayer_height_lt V b C d₁ p₁ kc (by rw [hl₁]; exact hmem))
          fs₂
      rw [hstep, list_map_eq_iff_forall₂']
      have hrel :
          ∀ (xs ys : List (Nat × Place Node H)),
            (∀ x ∈ xs, placeHeight V b x.2 < ht ∧ x.2.WF (d₁ + x.1)) →
            (∀ y ∈ ys, y.2.WF (d₂ + y.1)) →
            (List.Forall₂ (fun x y => x.1 = y.1 ∧
              eqCanonicalPlaceAt V b C (d₁ + x.1) x.2 (d₂ + x.1) y.2 = true) xs ys ↔
             List.Forall₂ (fun x y =>
              (x.1, canonTerm C (denoteAt V b (d₁ + x.1) x.2)) =
              (y.1, canonTerm C (denoteAt V b (d₂ + y.1) y.2))) xs ys) := by
        intro xs ys hxs hys
        induction xs generalizing ys with
        | nil =>
          cases ys with
          | nil => simp
          | cons _ _ => constructor <;> (intro h; cases h)
        | cons x xs ihx =>
          cases ys with
          | nil => constructor <;> (intro h; cases h)
          | cons y ys =>
            simp only [List.forall₂_cons]
            refine and_congr ?_ (ihx ys
              (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
              (fun z hz => hys z (List.mem_cons_of_mem _ hz)))
            rw [Prod.mk.injEq]
            refine and_congr_right fun hkeq => ?_
            obtain ⟨hlt, hwx⟩ := hxs x List.mem_cons_self
            have hwy := hys y List.mem_cons_self
            rw [← hkeq] at hwy ⊢
            exact ih _ hlt hwx hwy rfl
      exact hrel fs₁ fs₂
        (fun x hx => ⟨hht ▸ openCanonicalLayer_height_lt V b C d₁ p₁ x (by rw [hl₁]; exact hx),
          hwf_fs₁ x hx⟩)
        hwf_fs₂
    · rename_i hne1 hne2
      cases hl₁ : openCanonicalLayer V b C d₁ p₁ <;> cases hl₂ : openCanonicalLayer V b C d₂ p₂
      · exact False.elim (hne1 _ _ hl₁ hl₂)
      · simp [NodeForm.mapWithBinders]
      · simp [NodeForm.mapWithBinders]
      · exact False.elim (hne2 _ _ _ _ hl₁ hl₂)

/-! ### O(1) lazy wrapping and `matchPlaceModulo` -/

/-- Check in O(1), given an already-opened canonical layer `nf`, whether
wrapping the place in unary head `inv` stays canonical (does not cancel back). -/
def canWrapLayer [DecidableEq H] (C : CancelSpec H) (inv : H) :
    NodeForm H (Place Node H) → Bool
  | .op hd' [(0, _)] => decide ((inv, hd') ∉ C.pairs)
  | _ => true

private theorem term_ne_node_node {h₁ h₂ : H} {x : Term H} :
    x ≠ .node h₁ (.cons 0 (.node h₂ (.cons 0 x .nil)) .nil) := by
  intro heq
  have hsz := congrArg sizeOf heq
  simp only [Term.node.sizeOf_spec, Fields.cons.sizeOf_spec, Fields.nil.sizeOf_spec] at hsz
  omega

theorem canWrapLayer_iff [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) (C : CancelSpec H)
    {d : Nat} {p : Place Node H} (hp : p.WF d) (inv : H) :
    canWrapLayer C inv (openCanonicalLayer V b C d p) = true ↔
      cancelTerm C inv (.cons 0 (canonTerm C (denoteAt V b d p)) .nil) =
        .node inv (.cons 0 (canonTerm C (denoteAt V b d p)) .nil) := by
  have hlayer := openCanonicalLayer_denoteAt_term V b C d hp
  cases ho : openCanonicalLayer V b C d p with
  | bvar m =>
    rw [ho] at hlayer
    simp [canWrapLayer, hlayer, cancelTerm]
  | op hd' fs =>
    rw [ho] at hlayer
    rw [hlayer]
    cases fs with
    | nil => simp [canWrapLayer, denoteCanonFields, cancelTerm]
    | cons kc₁ rest =>
      cases kc₁ with
      | mk k₁ x =>
        cases k₁ with
        | succ _ => simp [canWrapLayer, denoteCanonFields, cancelTerm]
        | zero =>
          cases rest with
          | cons _ _ => simp [canWrapLayer, denoteCanonFields, cancelTerm]
          | nil =>
            simp only [canWrapLayer, denoteCanonFields, Nat.add_zero, cancelTerm,
              decide_eq_true_eq]
            by_cases hmem : (inv, hd') ∈ C.pairs
            · simp only [hmem, not_true_eq_false, ite_true, false_iff]
              exact term_ne_node_node
            · simp [hmem]

mutual

  /-- **Zero-materialization cancellation-modulo matcher (`matchPlaceModulo`)**:
  matches `pat` against `p` modulo `C`.
  * Exposes heads lazily through `openCanonicalLayer`.
  * Compares repeated metavariables modulo `C` via `eqCanonicalPlaceAt`.
  * For unary 0-binder patterns `q(subpat)` and pairs `(q, inv) ∈ C.pairs`
    where `canWrapLayer C inv nf = true`, lazily wraps `.app inv [p]` in O(1)
    (zero copying) and recurses on `subpat`. -/
  def matchPlaceModulo [DecidableEq Var] [DecidableEq H]
      (V : Backing S B Node) (b : B) (C : CancelSpec H) :
      Nat → TreePat H Var → Subst Var (Nat × Place Node H) → Place Node H →
      List (Subst Var (Nat × Place Node H))
    | d, .mvar v, σ, p =>
      match σ v with
      | some (d', q) => if eqCanonicalPlaceAt V b C d' q d p then [σ] else []
      | none => [Function.update σ v (some (d, p))]
    | d, .idx n, σ, p =>
      match openCanonicalLayer V b C d p with
      | .bvar m => if m = n then [σ] else []
      | .op _ _ => []
    | d, .node h ps, σ, p =>
      (match openCanonicalLayer V b C d p with
        | .op h' fs => if h = h' then matchPlaceFieldsModulo V b C d ps σ fs else []
        | .bvar _ => []) ++
      (match ps with
        | .cons 0 subpat .nil =>
          C.pairs.flatMap fun pr =>
            if pr.1 = h && canWrapLayer C pr.2 (openCanonicalLayer V b C d p) then
              matchPlaceModulo V b C d subpat σ (.app pr.2 [p])
            else []
        | _ => [])

  def matchPlaceFieldsModulo [DecidableEq Var] [DecidableEq H]
      (V : Backing S B Node) (b : B) (C : CancelSpec H) :
      Nat → TreePatFields H Var → Subst Var (Nat × Place Node H) →
      List (Nat × Place Node H) → List (Subst Var (Nat × Place Node H))
    | _, .nil, σ, [] => [σ]
    | d, .cons k pat rest, σ, (k', child) :: fs =>
      if k = k' then
        (matchPlaceModulo V b C (d + k) pat σ child).flatMap fun σ' =>
          matchPlaceFieldsModulo V b C d rest σ' fs
      else []
    | _, .nil, _, _ :: _ => []
    | _, .cons _ _ _, _, [] => []

end

theorem matchPlaceModulo_node [DecidableEq Var] [DecidableEq H]
    (V : Backing S B Node) (b : B) (C : CancelSpec H)
    (d : Nat) (h : H) (ps : TreePatFields H Var)
    (σ : Subst Var (Nat × Place Node H)) (p : Place Node H) :
    matchPlaceModulo V b C d (.node h ps) σ p =
      (match openCanonicalLayer V b C d p with
        | .op h' fs => if h = h' then matchPlaceFieldsModulo V b C d ps σ fs else []
        | .bvar _ => []) ++
      (match ps with
        | .cons 0 subpat .nil =>
          C.pairs.flatMap fun pr =>
            if pr.1 = h && canWrapLayer C pr.2 (openCanonicalLayer V b C d p) then
              matchPlaceModulo V b C d subpat σ (.app pr.2 [p])
            else []
        | _ => []) := by
  cases ps with
  | nil => rfl
  | cons k subpat rest =>
    cases k with
    | succ _ => rfl
    | zero => cases rest <;> rfl

mutual

  theorem matchPlaceModulo_wf [DecidableEq Var] [DecidableEq H]
      (V : Backing S B Node) (b : B) (C : CancelSpec H) :
      ∀ (d : Nat) (pat : TreePat H Var) (σ : Subst Var (Nat × Place Node H)) (p : Place Node H),
        SubstWF σ → p.WF d → ∀ τ ∈ matchPlaceModulo V b C d pat σ p, SubstWF τ
    | d, .mvar v, σ, p, hσ, hp, τ, hmem => by
      simp only [matchPlaceModulo] at hmem
      cases hv : σ v with
      | some dq =>
        simp only [hv] at hmem
        split at hmem
        · cases List.mem_singleton.mp hmem; exact hσ
        · cases hmem
      | none =>
        simp only [hv] at hmem
        cases List.mem_singleton.mp hmem
        exact substWF_update hσ hp
    | d, .idx n, σ, p, hσ, _, τ, hmem => by
      simp only [matchPlaceModulo] at hmem
      cases ho : openCanonicalLayer V b C d p with
      | bvar m =>
        simp only [ho] at hmem
        split at hmem
        · cases List.mem_singleton.mp hmem; exact hσ
        · cases hmem
      | op _ _ => simp [ho] at hmem
    | d, .node h ps, σ, p, hσ, hp, τ, hmem => by
      simp only [matchPlaceModulo_node, List.mem_append] at hmem
      rcases hmem with hdir | hwrap
      · cases ho : openCanonicalLayer V b C d p with
        | bvar _ => simp [ho] at hdir
        | op h' fs =>
          simp only [ho] at hdir
          split at hdir
          · have hfs : ∀ kc ∈ fs, kc.2.WF (d + kc.1) := fun kc hm =>
              openCanonicalLayer_wf V b C d hp kc (by rw [ho]; exact hm)
            exact matchPlaceFieldsModulo_wf V b C d ps σ fs hσ hfs τ hdir
          · cases hdir
      · cases ps with
        | nil => cases hwrap
        | cons k subpat rest =>
          cases k with
          | succ _ => cases hwrap
          | zero =>
            cases rest with
            | cons _ _ _ => cases hwrap
            | nil =>
              simp only [List.mem_flatMap] at hwrap
              obtain ⟨pr, _, hmem'⟩ := hwrap
              split at hmem'
              · have hpw : (Place.app pr.2 [p]).WF d := by
                  rw [Place.wf_app]
                  intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact hp
                exact matchPlaceModulo_wf V b C d subpat σ (.app pr.2 [p]) hσ hpw τ hmem'
              · cases hmem'

  theorem matchPlaceFieldsModulo_wf [DecidableEq Var] [DecidableEq H]
      (V : Backing S B Node) (b : B) (C : CancelSpec H) :
      ∀ (d : Nat) (ps : TreePatFields H Var) (σ : Subst Var (Nat × Place Node H))
        (fs : List (Nat × Place Node H)),
        SubstWF σ → (∀ kc ∈ fs, kc.2.WF (d + kc.1)) →
        ∀ τ ∈ matchPlaceFieldsModulo V b C d ps σ fs, SubstWF τ
    | _, .nil, σ, [], hσ, _, τ, hmem => by
      simp only [matchPlaceFieldsModulo, List.mem_singleton] at hmem
      subst hmem; exact hσ
    | _, .nil, _, _ :: _, _, _, _, hmem => by simp [matchPlaceFieldsModulo] at hmem
    | _, .cons _ _ _, _, [], _, _, _, hmem => by simp [matchPlaceFieldsModulo] at hmem
    | d, .cons k pat rest, σ, (k', child) :: fs, hσ, hfs, τ, hmem => by
      simp only [matchPlaceFieldsModulo] at hmem
      split at hmem
      · rename_i hk
        subst hk
        simp only [List.mem_flatMap] at hmem
        obtain ⟨σ', h1, h2⟩ := hmem
        have hσ' := matchPlaceModulo_wf V b C (d + k) pat σ child hσ
          (hfs (k, child) List.mem_cons_self) σ' h1
        exact matchPlaceFieldsModulo_wf V b C d rest σ' fs hσ'
          (fun kc hm => hfs kc (List.mem_cons_of_mem _ hm)) τ h2
      · cases hmem

end

mutual

  theorem matchPlaceModulo_wellShaped [DecidableEq Var] [DecidableEq H]
      (V : Backing S B Node) (b : B) (C : CancelSpec H) (hC : C.ValidFor S) :
      ∀ (d : Nat) (pat : TreePat H Var) (σ : Subst Var (Nat × Place Node H)) (p : Place Node H),
        SubstWellShaped S σ → p.WellShaped S →
        ∀ τ ∈ matchPlaceModulo V b C d pat σ p, SubstWellShaped S τ
    | d, .mvar v, σ, p, hσ, hp, τ, hmem => by
      simp only [matchPlaceModulo] at hmem
      cases hv : σ v with
      | some dq =>
        simp only [hv] at hmem
        split at hmem
        · cases List.mem_singleton.mp hmem; exact hσ
        · cases hmem
      | none =>
        simp only [hv] at hmem
        cases List.mem_singleton.mp hmem
        exact substWellShaped_update hσ hp
    | d, .idx n, σ, p, hσ, _, τ, hmem => by
      simp only [matchPlaceModulo] at hmem
      cases ho : openCanonicalLayer V b C d p with
      | bvar m =>
        simp only [ho] at hmem
        split at hmem
        · cases List.mem_singleton.mp hmem; exact hσ
        · cases hmem
      | op _ _ => simp [ho] at hmem
    | d, .node h ps, σ, p, hσ, hp, τ, hmem => by
      simp only [matchPlaceModulo_node, List.mem_append] at hmem
      rcases hmem with hdir | hwrap
      · cases ho : openCanonicalLayer V b C d p with
        | bvar _ => simp [ho] at hdir
        | op h' fs =>
          simp only [ho] at hdir
          split at hdir
          · have hfs : ∀ kc ∈ fs, kc.2.WellShaped S := fun kc hm =>
              openCanonicalLayer_wellShaped V b C d hp kc (by rw [ho]; exact hm)
            exact matchPlaceFieldsModulo_wellShaped V b C hC d ps σ fs hσ hfs τ hdir
          · cases hdir
      · cases ps with
        | nil => cases hwrap
        | cons k subpat rest =>
          cases k with
          | succ _ => cases hwrap
          | zero =>
            cases rest with
            | cons _ _ _ => cases hwrap
            | nil =>
              simp only [List.mem_flatMap] at hwrap
              obtain ⟨pr, hpr, hmem'⟩ := hwrap
              split at hmem'
              · have hpsh : (Place.app pr.2 [p]).WellShaped S := by
                  rw [Place.wellShaped_app]
                  refine ⟨(hC pr hpr).2, fun a ha => ?_⟩
                  simp only [List.mem_singleton] at ha; subst ha; exact hp
                exact matchPlaceModulo_wellShaped V b C hC d subpat σ (.app pr.2 [p]) hσ hpsh τ hmem'
              · cases hmem'

  theorem matchPlaceFieldsModulo_wellShaped [DecidableEq Var] [DecidableEq H]
      (V : Backing S B Node) (b : B) (C : CancelSpec H) (hC : C.ValidFor S) :
      ∀ (d : Nat) (ps : TreePatFields H Var) (σ : Subst Var (Nat × Place Node H))
        (fs : List (Nat × Place Node H)),
        SubstWellShaped S σ → (∀ kc ∈ fs, kc.2.WellShaped S) →
        ∀ τ ∈ matchPlaceFieldsModulo V b C d ps σ fs, SubstWellShaped S τ
    | _, .nil, σ, [], hσ, _, τ, hmem => by
      simp only [matchPlaceFieldsModulo, List.mem_singleton] at hmem
      subst hmem; exact hσ
    | _, .nil, _, _ :: _, _, _, _, hmem => by simp [matchPlaceFieldsModulo] at hmem
    | _, .cons _ _ _, _, [], _, _, _, hmem => by simp [matchPlaceFieldsModulo] at hmem
    | d, .cons k pat rest, σ, (k', child) :: fs, hσ, hfs, τ, hmem => by
      simp only [matchPlaceFieldsModulo] at hmem
      split at hmem
      · rename_i hk
        subst hk
        simp only [List.mem_flatMap] at hmem
        obtain ⟨σ', h1, h2⟩ := hmem
        have hσ' := matchPlaceModulo_wellShaped V b C hC (d + k) pat σ child hσ
          (hfs (k, child) List.mem_cons_self) σ' h1
        exact matchPlaceFieldsModulo_wellShaped V b C hC d rest σ' fs hσ'
          (fun kc hm => hfs kc (List.mem_cons_of_mem _ hm)) τ h2
      · cases hmem

end

mutual

  theorem matchPlaceModulo_extends_only [DecidableEq Var] [DecidableEq H]
      (V : Backing S B Node) (b : B) (C : CancelSpec H) :
      ∀ (d : Nat) (pat : TreePat H Var) (σ : Subst Var (Nat × Place Node H)) (p : Place Node H),
        ∀ τ ∈ matchPlaceModulo V b C d pat σ p,
          Extends σ τ ∧ ∀ v, v ∉ pat.vars → τ v = σ v
    | d, .mvar v, σ, p, τ, hmem => by
      simp only [matchPlaceModulo] at hmem
      cases hv : σ v with
      | some dq =>
        simp only [hv] at hmem
        split at hmem
        · cases List.mem_singleton.mp hmem; exact ⟨Extends.refl _, fun _ _ => rfl⟩
        · cases hmem
      | none =>
        simp only [hv] at hmem
        cases List.mem_singleton.mp hmem
        refine ⟨fun w x hx => ?_, fun w hnot => ?_⟩
        · have hne : w ≠ v := fun heq => by rw [heq, hv] at hx; cases hx
          simp [Function.update, hne, hx]
        · have hne : w ≠ v := by simpa [TreePat.vars] using hnot
          simp [Function.update, hne]
    | d, .idx n, σ, p, τ, hmem => by
      simp only [matchPlaceModulo] at hmem
      cases ho : openCanonicalLayer V b C d p with
      | bvar m =>
        simp only [ho] at hmem
        split at hmem
        · cases List.mem_singleton.mp hmem; exact ⟨Extends.refl _, fun _ _ => rfl⟩
        · cases hmem
      | op _ _ => simp [ho] at hmem
    | d, .node h ps, σ, p, τ, hmem => by
      simp only [matchPlaceModulo_node, List.mem_append] at hmem
      rcases hmem with hdir | hwrap
      · cases ho : openCanonicalLayer V b C d p with
        | bvar _ => simp [ho] at hdir
        | op h' fs =>
          simp only [ho] at hdir
          split at hdir
          · obtain ⟨hext, honly⟩ := matchPlaceFieldsModulo_extends_only V b C d ps σ fs τ hdir
            exact ⟨hext, fun v hnot => honly v (by simpa [TreePat.vars] using hnot)⟩
          · cases hdir
      · cases ps with
        | nil => cases hwrap
        | cons k subpat rest =>
          cases k with
          | succ _ => cases hwrap
          | zero =>
            cases rest with
            | cons _ _ _ => cases hwrap
            | nil =>
              simp only [List.mem_flatMap] at hwrap
              obtain ⟨pr, _, hmem'⟩ := hwrap
              split at hmem'
              · obtain ⟨hext, honly⟩ :=
                  matchPlaceModulo_extends_only V b C d subpat σ (.app pr.2 [p]) τ hmem'
                exact ⟨hext, fun v hnot => honly v (by simpa [TreePat.vars, TreePatFields.vars] using hnot)⟩
              · cases hmem'

  theorem matchPlaceFieldsModulo_extends_only [DecidableEq Var] [DecidableEq H]
      (V : Backing S B Node) (b : B) (C : CancelSpec H) :
      ∀ (d : Nat) (ps : TreePatFields H Var) (σ : Subst Var (Nat × Place Node H))
        (fs : List (Nat × Place Node H)),
        ∀ τ ∈ matchPlaceFieldsModulo V b C d ps σ fs,
          Extends σ τ ∧ ∀ v, v ∉ ps.vars → τ v = σ v
    | _, .nil, σ, [], τ, hmem => by
      simp only [matchPlaceFieldsModulo, List.mem_singleton] at hmem
      subst hmem; exact ⟨Extends.refl _, fun _ _ => rfl⟩
    | _, .nil, _, _ :: _, _, hmem => by simp [matchPlaceFieldsModulo] at hmem
    | _, .cons _ _ _, _, [], _, hmem => by simp [matchPlaceFieldsModulo] at hmem
    | d, .cons k pat rest, σ, (k', child) :: fs, τ, hmem => by
      simp only [matchPlaceFieldsModulo] at hmem
      split at hmem
      · rename_i hk
        subst hk
        simp only [List.mem_flatMap] at hmem
        obtain ⟨σ', h1, h2⟩ := hmem
        obtain ⟨g1, o1⟩ := matchPlaceModulo_extends_only V b C (d + k) pat σ child σ' h1
        obtain ⟨g2, o2⟩ := matchPlaceFieldsModulo_extends_only V b C d rest σ' fs τ h2
        refine ⟨g1.trans g2, fun v hnot => ?_⟩
        simp only [TreePatFields.vars, Finset.mem_union, not_or] at hnot
        rw [o2 v hnot.2, o1 v hnot.1]
      · cases hmem

end

/-! ### Term-level canonical modulo matcher (`matchTModulo`) and exact commutation -/

mutual
  /-- Pure term-level matcher modulo `C` on canonical (`SettledTerm C`) terms. -/
  def matchTModulo [DecidableEq Var] [DecidableEq H] (C : CancelSpec H) :
      TreePat H Var → Subst Var (Term H) → Term H → List (Subst Var (Term H))
    | .mvar v, σ, t =>
      match σ v with
      | some u => if u = t then [σ] else []
      | none => [Function.update σ v (some t)]
    | .idx n, σ, t => if t = .idx n then [σ] else []
    | .node h ps, σ, t =>
      (match t with
        | .node h' fs => if h = h' then matchFieldsTModulo C ps σ fs else []
        | .idx _ => []) ++
      (match ps with
        | .cons 0 subpat .nil =>
          C.pairs.flatMap fun pr =>
            if pr.1 = h ∧ cancelTerm C pr.2 (.cons 0 t .nil) = .node pr.2 (.cons 0 t .nil) then
              matchTModulo C subpat σ (.node pr.2 (.cons 0 t .nil))
            else []
        | _ => [])

  def matchFieldsTModulo [DecidableEq Var] [DecidableEq H] (C : CancelSpec H) :
      TreePatFields H Var → Subst Var (Term H) → Fields H → List (Subst Var (Term H))
    | .nil, σ, .nil => [σ]
    | .cons k pat rest, σ, .cons k' t ts =>
      if k = k' then
        (matchTModulo C pat σ t).flatMap fun σ' => matchFieldsTModulo C rest σ' ts
      else []
    | .nil, _, .cons _ _ _ => []
    | .cons _ _ _, _, .nil => []
end

theorem matchTModulo_node [DecidableEq Var] [DecidableEq H] (C : CancelSpec H)
    (h : H) (ps : TreePatFields H Var) (σ : Subst Var (Term H)) (t : Term H) :
    matchTModulo C (.node h ps) σ t =
      (match t with
        | .node h' fs => if h = h' then matchFieldsTModulo C ps σ fs else []
        | .idx _ => []) ++
      (match ps with
        | .cons 0 subpat .nil =>
          C.pairs.flatMap fun pr =>
            if pr.1 = h ∧ cancelTerm C pr.2 (.cons 0 t .nil) = .node pr.2 (.cons 0 t .nil) then
              matchTModulo C subpat σ (.node pr.2 (.cons 0 t .nil))
            else []
        | _ => []) := by
  cases ps with
  | nil => rfl
  | cons k subpat rest =>
    cases k with
    | succ _ => rfl
    | zero => cases rest <;> rfl

/-- Denote a place substitution into canonical `Term H` values. -/
def denoteCanonSubst [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) (C : CancelSpec H)
    (σ : Subst Var (Nat × Place Node H)) : Subst Var (Term H) :=
  fun v => (denoteSubst V b σ v).map (canonTerm C)

theorem denoteCanonSubst_update [DecidableEq Var] [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) (C : CancelSpec H)
    (σ : Subst Var (Nat × Place Node H)) (v : Var) (d : Nat) (p : Place Node H) :
    denoteCanonSubst V b C (Function.update σ v (some (d, p))) =
      Function.update (denoteCanonSubst V b C σ) v (some (canonTerm C (denoteAt V b d p))) := by
  funext w
  by_cases h : w = v
  · subst h; simp [denoteCanonSubst, denoteSubst]
  · simp [denoteCanonSubst, denoteSubst, Function.update, h]

mutual

  /-- **Exact commutation of `matchPlaceModulo` with `matchTModulo`**: matching
  lazily on `Place`s and canonically denoting each output matches `matchTModulo`
  on canonical terms list-for-list. -/
  theorem matchPlaceModulo_commutes [DecidableEq Var] [DecidableEq H]
      (V : Backing (termBindingSyntax H) B Node) (b : B) (C : CancelSpec H) :
      ∀ (d : Nat) (pat : TreePat H Var) (σ : Subst Var (Nat × Place Node H)) (p : Place Node H),
        SubstWF σ → p.WF d →
        (matchPlaceModulo V b C d pat σ p).map (denoteCanonSubst V b C) =
          matchTModulo C pat (denoteCanonSubst V b C σ) (canonTerm C (denoteAt V b d p))
    | d, .mvar v, σ, p, hσ, hp => by
      simp only [matchPlaceModulo, matchTModulo]
      cases hv : σ v with
      | some dq =>
        obtain ⟨d', q⟩ := dq
        have hq := hσ v d' q hv
        have hdv : denoteCanonSubst V b C σ v = some (canonTerm C (denoteAt V b d' q)) := by
          simp [denoteCanonSubst, denoteSubst, hv]
        simp only [hdv]
        have heq := eqCanonicalPlaceAt_iff V b C hq hp
        by_cases htest : eqCanonicalPlaceAt V b C d' q d p = true
        · rw [ite_eq_left htest, ite_eq_left (heq.mp htest)]; rfl
        · rw [ite_eq_right htest, ite_eq_right (fun e => htest (heq.mpr e))]; rfl
      | none =>
        have hdv : denoteCanonSubst V b C σ v = none := by
          simp [denoteCanonSubst, denoteSubst, hv]
        simp only [hdv, List.map_cons, List.map_nil, denoteCanonSubst_update]
    | d, .idx n, σ, p, _, hp => by
      have hlayer := openCanonicalLayer_denoteAt_term V b C d hp
      simp only [matchPlaceModulo, matchTModulo]
      cases ho : openCanonicalLayer V b C d p with
      | bvar m =>
        simp only [ho] at hlayer
        rw [hlayer]
        simp only [Term.idx.injEq]
        by_cases hm : m = n <;> simp [hm]
      | op h fs =>
        simp only [ho] at hlayer
        rw [hlayer]
        simp
    | d, .node h ps, σ, p, hσ, hp => by
      have hlayer := openCanonicalLayer_denoteAt_term V b C d hp
      simp only [matchPlaceModulo_node, matchTModulo_node, List.map_append]
      congr 1
      · cases ho : openCanonicalLayer V b C d p with
        | bvar m =>
          rw [ho] at hlayer
          rw [hlayer]
          rfl
        | op h' fs =>
          rw [ho] at hlayer
          rw [hlayer]
          dsimp only
          by_cases he : h = h'
          · rw [ite_eq_left he, ite_eq_left he]
            have hfs : ∀ kc ∈ fs, kc.2.WF (d + kc.1) := fun kc hm =>
              openCanonicalLayer_wf V b C d hp kc (by rw [ho]; exact hm)
            exact matchPlaceFieldsModulo_commutes V b C d ps σ fs hσ hfs
          · rw [ite_eq_right he, ite_eq_right he]; rfl
      · cases ps with
        | nil => rfl
        | cons k subpat rest =>
          cases k with
          | succ _ => rfl
          | zero =>
            cases rest with
            | cons _ _ _ => rfl
            | nil =>
              change (C.pairs.flatMap fun pr =>
                  if (decide (pr.1 = h) && canWrapLayer C pr.2 (openCanonicalLayer V b C d p)) = true then
                    matchPlaceModulo V b C d subpat σ (.app pr.2 [p])
                  else []).map (denoteCanonSubst V b C) =
                C.pairs.flatMap fun pr =>
                  if pr.1 = h ∧ cancelTerm C pr.2 (.cons 0 (canonTerm C (denoteAt V b d p)) .nil) =
                      .node pr.2 (.cons 0 (canonTerm C (denoteAt V b d p)) .nil) then
                    matchTModulo C subpat (denoteCanonSubst V b C σ)
                      (.node pr.2 (.cons 0 (canonTerm C (denoteAt V b d p)) .nil))
                  else []
              rw [List.map_flatMap]
              congr 1
              funext pr
              have hwrap := canWrapLayer_iff V b C hp pr.2
              by_cases hcond : (pr.1 = h ∧ canWrapLayer C pr.2 (openCanonicalLayer V b C d p) = true)
              · obtain ⟨h1, h2⟩ := hcond
                have h2' := hwrap.mp h2
                have hbool : (decide (pr.1 = h) && canWrapLayer C pr.2 (openCanonicalLayer V b C d p)) = true := by
                  simp [h1, h2]
                rw [ite_eq_left hbool, ite_eq_left ⟨h1, h2'⟩]
                have hpw : (Place.app pr.2 [p]).WF d := by
                  rw [Place.wf_app]; intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact hp
                have hcan_app : canonTerm C (denoteAt V b d (.app pr.2 [p])) =
                    .node pr.2 (.cons 0 (canonTerm C (denoteAt V b d p)) .nil) := by
                  rw [denoteAt_app]
                  simpa [termBindingSyntax, listToFields, canonTerm, canonFields] using h2'
                rw [← hcan_app]
                exact matchPlaceModulo_commutes V b C d subpat σ (.app pr.2 [p]) hσ hpw
              · have hbool : (decide (pr.1 = h) && canWrapLayer C pr.2 (openCanonicalLayer V b C d p)) = false := by
                  cases hb : decide (pr.1 = h) && canWrapLayer C pr.2 (openCanonicalLayer V b C d p) with
                  | false => rfl
                  | true =>
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
                    exact False.elim (hcond hb)
                have hprop : ¬ (pr.1 = h ∧
                    cancelTerm C pr.2 (.cons 0 (canonTerm C (denoteAt V b d p)) .nil) =
                    .node pr.2 (.cons 0 (canonTerm C (denoteAt V b d p)) .nil)) := by
                  rintro ⟨h1, h2'⟩
                  exact hcond ⟨h1, hwrap.mpr h2'⟩
                simp [hbool, hprop]

  theorem matchPlaceFieldsModulo_commutes [DecidableEq Var] [DecidableEq H]
      (V : Backing (termBindingSyntax H) B Node) (b : B) (C : CancelSpec H) :
      ∀ (d : Nat) (ps : TreePatFields H Var) (σ : Subst Var (Nat × Place Node H))
        (fs : List (Nat × Place Node H)),
        SubstWF σ → (∀ kc ∈ fs, kc.2.WF (d + kc.1)) →
        (matchPlaceFieldsModulo V b C d ps σ fs).map (denoteCanonSubst V b C) =
          matchFieldsTModulo C ps (denoteCanonSubst V b C σ) (denoteCanonFields V b C d fs)
    | _, .nil, σ, [], _, _ => rfl
    | _, .nil, _, _ :: _, _, _ => rfl
    | _, .cons _ _ _, _, [], _, _ => rfl
    | d, .cons k pat rest, σ, (k', child) :: fs, hσ, hfs => by
      simp only [matchPlaceFieldsModulo, denoteCanonFields, matchFieldsTModulo]
      by_cases hk : k = k'
      · rw [ite_eq_left hk, ite_eq_left hk]
        subst hk
        have hchild : child.WF (d + k) := hfs (k, child) List.mem_cons_self
        rw [List.map_flatMap, ← matchPlaceModulo_commutes V b C (d + k) pat σ child hσ hchild,
          List.flatMap_map]
        refine List.flatMap_congr fun σ' hσ' => ?_
        have hσ'wf := matchPlaceModulo_wf V b C (d + k) pat σ child hσ hchild σ' hσ'
        exact matchPlaceFieldsModulo_commutes V b C d rest σ' fs hσ'wf
          (fun kc hm => hfs kc (List.mem_cons_of_mem _ hm))
      · rw [ite_eq_right hk, ite_eq_right hk]; rfl

end

/-! ### Soundness, completeness, and minimality of `matchTModulo` -/

mutual

  theorem matchTModulo_sound [DecidableEq Var] [DecidableEq H] (C : CancelSpec H) :
      ∀ (pat : TreePat H Var) (σ : Subst Var (Term H)) (t : Term H),
        SettledTerm C t →
        ∀ τ ∈ matchTModulo C pat σ t,
          Extends σ τ ∧ (∀ v, v ∉ pat.vars → τ v = σ v) ∧
          ∃ u, pat.inst τ = some u ∧ canonTerm C u = t
    | .mvar v, σ, t, ht, τ, hmem => by
      simp only [matchTModulo] at hmem
      cases hv : σ v with
      | some u =>
        simp only [hv] at hmem
        split at hmem
        · rename_i heq
          subst heq
          cases List.mem_singleton.mp hmem
          exact ⟨Extends.refl _, fun _ _ => rfl, u, hv, ht.canonTerm_eq⟩
        · cases hmem
      | none =>
        simp only [hv] at hmem
        cases List.mem_singleton.mp hmem
        refine ⟨fun w a ha => ?_, fun w hnot => ?_, t, by simp [TreePat.inst], ht.canonTerm_eq⟩
        · have hne : w ≠ v := fun heq => by rw [heq, hv] at ha; cases ha
          simp [Function.update, hne, ha]
        · have hne : w ≠ v := by simpa [TreePat.vars] using hnot
          simp [Function.update, hne]
    | .idx n, σ, t, _, τ, hmem => by
      simp only [matchTModulo] at hmem
      split at hmem
      · rename_i heq
        subst heq
        cases List.mem_singleton.mp hmem
        exact ⟨Extends.refl _, fun _ _ => rfl, .idx n, rfl, rfl⟩
      · cases hmem
    | .node h ps, σ, t, ht, τ, hmem => by
      simp only [matchTModulo_node, List.mem_append] at hmem
      rcases hmem with hdir | hwrap
      · cases t with
        | idx _ => cases hdir
        | node h' fs =>
          dsimp only at hdir
          split at hdir
          · rename_i heq
            subst heq
            cases ht with
            | node _ hfs hfree =>
              obtain ⟨hext, honly, us, hus, hcan⟩ :=
                matchFieldsTModulo_sound C ps σ fs hfs τ hdir
              refine ⟨hext, fun v hnot => honly v (by simpa [TreePat.vars] using hnot),
                .node h us, by simp [TreePat.inst, hus], ?_⟩
              simp only [canonTerm, hcan, hfree]
          · cases hdir
      · cases ps with
        | nil => cases hwrap
        | cons k subpat rest =>
          cases k with
          | succ _ => cases hwrap
          | zero =>
            cases rest with
            | cons _ _ _ => cases hwrap
            | nil =>
              simp only [List.mem_flatMap] at hwrap
              obtain ⟨pr, hpr, hmem'⟩ := hwrap
              split at hmem'
              · rename_i hcond
                obtain ⟨rfl, hfree⟩ := hcond
                have hwrap_settled : SettledTerm C (.node pr.2 (.cons 0 t .nil)) :=
                  .node pr.2 (.cons 0 ht .nil) hfree
                obtain ⟨hext, honly, u, hu, hcan⟩ :=
                  matchTModulo_sound C subpat σ (.node pr.2 (.cons 0 t .nil)) hwrap_settled τ hmem'
                refine ⟨hext, fun v hnot => honly v (by simpa [TreePat.vars, TreePatFields.vars] using hnot),
                  .node pr.1 (.cons 0 u .nil), by simp [TreePat.inst, TreePatFields.inst, hu], ?_⟩
                simp only [canonTerm, canonFields, hcan, cancelTerm, ite_eq_left hpr]
              · cases hmem'

  theorem matchFieldsTModulo_sound [DecidableEq Var] [DecidableEq H] (C : CancelSpec H) :
      ∀ (ps : TreePatFields H Var) (σ : Subst Var (Term H)) (fs : Fields H),
        SettledFields C fs →
        ∀ τ ∈ matchFieldsTModulo C ps σ fs,
          Extends σ τ ∧ (∀ v, v ∉ ps.vars → τ v = σ v) ∧
          ∃ us, ps.inst τ = some us ∧ canonFields C us = fs
    | .nil, σ, .nil, _, τ, hmem => by
      simp only [matchFieldsTModulo, List.mem_singleton] at hmem
      subst hmem
      exact ⟨Extends.refl _, fun _ _ => rfl, .nil, rfl, rfl⟩
    | .nil, _, .cons _ _ _, _, _, hmem => by simp [matchFieldsTModulo] at hmem
    | .cons _ _ _, _, .nil, _, _, hmem => by simp [matchFieldsTModulo] at hmem
    | .cons k pat rest, σ, .cons k' t ts, hfs, τ, hmem => by
      simp only [matchFieldsTModulo] at hmem
      split at hmem
      · rename_i hk
        subst hk
        cases hfs with
        | cons _ ht hts =>
          simp only [List.mem_flatMap] at hmem
          obtain ⟨σ', h1, h2⟩ := hmem
          obtain ⟨g1, o1, u, hu, hcu⟩ := matchTModulo_sound C pat σ t ht σ' h1
          obtain ⟨g2, o2, us, hus, hcus⟩ := matchFieldsTModulo_sound C rest σ' ts hts τ h2
          refine ⟨g1.trans g2, fun v hnot => ?_, .cons k u us, ?_, ?_⟩
          · simp only [TreePatFields.vars, Finset.mem_union, not_or] at hnot
            rw [o2 v hnot.2, o1 v hnot.1]
          · simp [TreePatFields.inst, Thinnings.inst_extends hu g2, hus]
          · simp [canonFields, hcu, hcus]
      · cases hmem

end

/-- A substitution whose range consists solely of settled (canonical) terms. -/
def SubstSettled [DecidableEq H] (C : CancelSpec H) (σ : Subst Var (Term H)) : Prop :=
  ∀ v t, σ v = some t → SettledTerm C t

mutual

  theorem matchTModulo_complete [DecidableEq Var] [DecidableEq H] (C : CancelSpec H) :
      ∀ (pat : TreePat H Var) (σ τ : Subst Var (Term H)) (t : Term H),
        SubstSettled C τ → SettledTerm C t →
        Extends σ τ → (∀ v, v ∉ pat.vars → τ v = σ v) →
        (∃ u, pat.inst τ = some u ∧ canonTerm C u = t) →
        τ ∈ matchTModulo C pat σ t
    | .mvar v, σ, τ, t, hτ, _, hext, honly, ⟨u, hinst, hcan⟩ => by
      simp only [TreePat.inst] at hinst
      have hu_eq : u = t := by
        rw [← hcan]
        exact (hτ v u hinst).canonTerm_eq.symm
      subst hu_eq
      simp only [matchTModulo]
      cases hv : σ v with
      | some w =>
        have htw := hext v w hv
        rw [hinst] at htw
        cases htw
        simp only [ite_true, List.mem_singleton]
        funext z
        by_cases hz : z = v
        · subst hz; rw [hinst, hv]
        · exact honly z (by simp [TreePat.vars, hz])
      | none =>
        simp only [List.mem_singleton]
        funext z
        by_cases hz : z = v
        · subst hz; simp [hinst]
        · simp [Function.update, hz, honly z (by simp [TreePat.vars, hz])]
    | .idx n, σ, τ, t, _, _, _, honly, ⟨u, hinst, hcan⟩ => by
      simp only [TreePat.inst, Option.some.injEq] at hinst
      subst hinst
      simp only [canonTerm] at hcan
      subst hcan
      simp only [matchTModulo, ite_true, List.mem_singleton]
      funext z
      exact honly z (by simp [TreePat.vars])
    | .node h ps, σ, τ, t, hτ, ht, hext, honly, ⟨u, hinst, hcan⟩ => by
      simp only [TreePat.inst, Option.map_eq_some_iff] at hinst
      obtain ⟨us, hus, rfl⟩ := hinst
      simp only [canonTerm] at hcan
      simp only [matchTModulo_node, List.mem_append]
      rcases cancelTerm_cases C h (canonFields C us) with ⟨inv, x, hshape, hmem, hres⟩ | hres
      · right
        rw [hres] at hcan
        subst hcan
        cases ps with
        | nil =>
          simp only [TreePatFields.inst, Option.some.injEq] at hus
          subst hus
          simp [canonFields] at hshape
        | cons k subpat rest =>
          simp only [TreePatFields.inst] at hus
          cases e1 : subpat.inst τ with
          | none => rw [e1] at hus; cases hus
          | some u₁ =>
            cases e2 : rest.inst τ with
            | none => rw [e1, e2] at hus; cases hus
            | some us₂ =>
              rw [e1, e2] at hus
              cases hus
              simp only [canonFields, Fields.cons.injEq] at hshape
              obtain ⟨rfl, hu₁_can, hus₂_can⟩ := hshape
              cases rest with
              | cons _ _ _ =>
                simp only [TreePatFields.inst] at e2
                cases ea : TreePat.inst τ _ <;> cases eb : TreePatFields.inst τ _ <;>
                  rw [ea, eb] at e2 <;> simp at e2
                subst e2
                simp [canonFields] at hus₂_can
              | nil =>
                have hsettled_u₁ : SettledTerm C (.node inv (.cons 0 x .nil)) := by
                  rw [← hu₁_can]; exact settled_canonTerm C u₁
                have hfree : cancelTerm C inv (.cons 0 x .nil) = .node inv (.cons 0 x .nil) := by
                  cases hsettled_u₁ with
                  | node _ _ hfr => exact hfr
                simp only [List.mem_flatMap]
                refine ⟨(h, inv), hmem, ?_⟩
                simp only [hfree, and_self, ite_true]
                exact matchTModulo_complete C subpat σ τ (.node inv (.cons 0 x .nil)) hτ
                  hsettled_u₁ hext (fun v hn => honly v (by simpa [TreePat.vars, TreePatFields.vars] using hn))
                  ⟨u₁, e1, hu₁_can⟩
      · left
        rw [hres] at hcan
        subst hcan
        simp only [ite_true]
        exact matchFieldsTModulo_complete C ps σ τ (canonFields C us) hτ
          (settled_canonFields C us) hext
          (fun v hn => honly v (by simpa [TreePat.vars] using hn))
          ⟨us, hus, rfl⟩

  theorem matchFieldsTModulo_complete [DecidableEq Var] [DecidableEq H] (C : CancelSpec H) :
      ∀ (ps : TreePatFields H Var) (σ τ : Subst Var (Term H)) (fs : Fields H),
        SubstSettled C τ → SettledFields C fs →
        Extends σ τ → (∀ v, v ∉ ps.vars → τ v = σ v) →
        (∃ us, ps.inst τ = some us ∧ canonFields C us = fs) →
        τ ∈ matchFieldsTModulo C ps σ fs
    | .nil, σ, τ, fs, _, _, _, honly, ⟨us, hus, hcan⟩ => by
      simp only [TreePatFields.inst, Option.some.injEq] at hus
      subst hus
      simp only [canonFields] at hcan
      subst hcan
      simp only [matchFieldsTModulo, List.mem_singleton]
      funext z
      exact honly z (by simp [TreePatFields.vars])
    | .cons k pat rest, σ, τ, fs, hτ, _, hext, honly, ⟨us, hus, hcan⟩ => by
      simp only [TreePatFields.inst] at hus
      cases e1 : pat.inst τ with
      | none => rw [e1] at hus; cases hus
      | some u₁ =>
        cases e2 : rest.inst τ with
        | none => rw [e1, e2] at hus; cases hus
        | some us₂ =>
          rw [e1, e2] at hus
          cases hus
          simp only [canonFields] at hcan
          subst hcan
          let σ' : Subst Var (Term H) := fun w => if w ∈ pat.vars then τ w else σ w
          have hσ'_settled : SubstSettled C σ' := by
            intro w t hw
            simp only [σ'] at hw
            split_ifs at hw with hm
            · exact hτ w t hw
            · exact hτ w t (hext w t hw)
          have hfirst : σ' ∈ matchTModulo C pat σ (canonTerm C u₁) := by
            refine matchTModulo_complete C pat σ σ' (canonTerm C u₁) hσ'_settled
              (settled_canonTerm C u₁)
              (fun w a ha => by
                simp only [σ']; split_ifs
                · exact hext w a ha
                · exact ha)
              (fun w hnot => by simp [σ', hnot])
              ⟨u₁, ?_, rfl⟩
            rw [← e1]
            exact TreePat.inst_local σ' τ pat fun w hw => by simp [σ', hw]
          simp only [matchFieldsTModulo, ite_true, List.mem_flatMap]
          refine ⟨σ', hfirst, matchFieldsTModulo_complete C rest σ' τ (canonFields C us₂) hτ
            (settled_canonFields C us₂) ?_ ?_ ⟨us₂, e2, rfl⟩⟩
          · intro w a ha
            simp only [σ'] at ha
            split_ifs at ha
            · exact ha
            · exact hext w a ha
          · intro w hnot
            simp only [σ']
            split_ifs with hw
            · rfl
            · exact honly w (by simp [TreePatFields.vars, hw, hnot])

end

private theorem nodup_flatMap_of_disjoint {α β : Type} {xs : List α} {f : α → List β}
    (hxs : xs.Nodup)
    (heach : ∀ a ∈ xs, (f a).Nodup)
    (hdisj : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ y, y ∈ f a → y ∉ f b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.nodup_cons] at hxs
    obtain ⟨hnot, hxs'⟩ := hxs
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨heach a List.mem_cons_self,
      ih hxs' (fun b hb => heach b (List.mem_cons_of_mem _ hb))
        (fun b hb c hc hne => hdisj b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc) hne),
      fun y hy y' hy' heq => ?_⟩
    subst heq
    obtain ⟨b, hb, hyb⟩ := List.mem_flatMap.mp hy'
    have hne : a ≠ b := fun heq => hnot (heq ▸ hb)
    exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem _ hb) hne y hy hyb

mutual

  /-- **No-duplicate minimality of `matchTModulo`**: when `C.pairs.Nodup` and `t`
  is canonical, no substitution appears twice. -/
  theorem matchTModulo_nodup [DecidableEq Var] [DecidableEq H] (C : CancelSpec H)
      (hnodup : C.pairs.Nodup) :
      ∀ (pat : TreePat H Var) (σ : Subst Var (Term H)) (t : Term H),
        SettledTerm C t → (matchTModulo C pat σ t).Nodup
    | .mvar v, σ, t, _ => by
      simp only [matchTModulo]
      cases σ v with
      | none => simp
      | some u =>
        dsimp only
        split <;> simp
    | .idx n, σ, t, _ => by
      simp only [matchTModulo]
      split <;> simp
    | .node h ps, σ, t, ht => by
      simp only [matchTModulo_node, List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · cases t with
        | idx _ => simp
        | node h' fs =>
          dsimp only
          split
          · cases ht with
            | node _ hfs _ => exact matchFieldsTModulo_nodup C hnodup ps σ fs hfs
          · simp
      · cases ps with
        | nil => simp
        | cons k subpat rest =>
          cases k with
          | succ _ => simp
          | zero =>
            cases rest with
            | cons _ _ _ => simp
            | nil =>
              change (C.pairs.flatMap fun pr =>
                if pr.1 = h ∧ cancelTerm C pr.2 (.cons 0 t .nil) = .node pr.2 (.cons 0 t .nil) then
                  matchTModulo C subpat σ (.node pr.2 (.cons 0 t .nil))
                else []).Nodup
              refine nodup_flatMap_of_disjoint hnodup ?_ ?_
              · intro pr _
                split
                · rename_i hcond
                  exact matchTModulo_nodup C hnodup subpat σ (.node pr.2 (.cons 0 t .nil))
                    (.node pr.2 (.cons 0 ht .nil) hcond.2)
                · simp
              · intro pr₁ _ pr₂ _ hne τ h1 h2
                split at h1
                · rename_i hc1
                  split at h2
                  · rename_i hc2
                    obtain ⟨_, _, u₁, hu₁, hcan₁⟩ := matchTModulo_sound C subpat σ
                      (.node pr₁.2 (.cons 0 t .nil)) (.node pr₁.2 (.cons 0 ht .nil) hc1.2) τ h1
                    obtain ⟨_, _, u₂, hu₂, hcan₂⟩ := matchTModulo_sound C subpat σ
                      (.node pr₂.2 (.cons 0 t .nil)) (.node pr₂.2 (.cons 0 ht .nil) hc2.2) τ h2
                    rw [hu₁] at hu₂
                    cases hu₂
                    rw [hcan₁] at hcan₂
                    have h2eq : pr₁.2 = pr₂.2 := by injection hcan₂
                    have h1eq : pr₁.1 = pr₂.1 := hc1.1.trans hc2.1.symm
                    exact hne (Prod.ext h1eq h2eq)
                  · cases h2
                · cases h1
      · intro τ₁ hdir τ₂ hwrap heq
        subst heq
        cases ps with
        | nil => cases hwrap
        | cons k subpat rest =>
          cases k with
          | succ _ => cases hwrap
          | zero =>
            cases rest with
            | cons _ _ _ => cases hwrap
            | nil =>
              cases t with
              | idx _ => cases hdir
              | node h' fs =>
                dsimp only at hdir hwrap
                split at hdir
                · rename_i heq
                  subst heq
                  cases ht with
                  | node _ hfs _ =>
                    cases fs with
                    | nil => simp [matchFieldsTModulo] at hdir
                    | cons k' inner fs' =>
                      simp only [matchFieldsTModulo] at hdir
                      split at hdir
                      · rename_i hk
                        subst hk
                        cases fs' with
                        | cons _ _ _ =>
                          simp only [List.mem_flatMap, matchFieldsTModulo] at hdir
                          obtain ⟨_, _, hnil⟩ := hdir; cases hnil
                        | nil =>
                          cases hfs with
                          | cons _ hinner _ =>
                            simp only [matchFieldsTModulo, List.mem_flatMap,
                              List.mem_singleton] at hdir
                            obtain ⟨σ', hσ', rfl⟩ := hdir
                            obtain ⟨_, _, u₁, hu₁, hcan₁⟩ :=
                              matchTModulo_sound C subpat σ inner hinner τ₁ hσ'
                            simp only [List.mem_flatMap] at hwrap
                            obtain ⟨pr, _, hwrap'⟩ := hwrap
                            split at hwrap'
                            · rename_i hc
                              obtain ⟨_, _, u₂, hu₂, hcan₂⟩ := matchTModulo_sound C subpat σ
                                (.node pr.2 (.cons 0 (.node h (.cons 0 inner .nil)) .nil))
                                (.node pr.2 (.cons 0 (.node h (.cons 0 hinner .nil) (by assumption)) .nil) hc.2)
                                τ₁ hwrap'
                              rw [hu₁] at hu₂
                              cases hu₂
                              rw [hcan₁] at hcan₂
                              exact term_ne_node_node hcan₂
                            · cases hwrap'
                      · cases hdir
                · cases hdir

  theorem matchFieldsTModulo_nodup [DecidableEq Var] [DecidableEq H] (C : CancelSpec H)
      (hnodup : C.pairs.Nodup) :
      ∀ (ps : TreePatFields H Var) (σ : Subst Var (Term H)) (fs : Fields H),
        SettledFields C fs → (matchFieldsTModulo C ps σ fs).Nodup
    | .nil, _, .nil, _ => by simp [matchFieldsTModulo]
    | .nil, _, .cons _ _ _, _ => by simp [matchFieldsTModulo]
    | .cons _ _ _, _, .nil, _ => by simp [matchFieldsTModulo]
    | .cons k pat rest, σ, .cons k' t ts, hfs => by
      simp only [matchFieldsTModulo]
      split
      · rename_i hk
        subst hk
        cases hfs with
        | cons _ ht hts =>
          refine nodup_flatMap_of_disjoint (matchTModulo_nodup C hnodup pat σ t ht)
            (fun σ' _ => matchFieldsTModulo_nodup C hnodup rest σ' ts hts) ?_
          intro σ₁ h1 σ₂ h2 hne τ hτ1 hτ2
          obtain ⟨g1, o1, u₁, hu₁, _⟩ := matchTModulo_sound C pat σ t ht σ₁ h1
          obtain ⟨g2, o2, u₂, hu₂, _⟩ := matchTModulo_sound C pat σ t ht σ₂ h2
          obtain ⟨e1, _, _⟩ := matchFieldsTModulo_sound C rest σ₁ ts hts τ hτ1
          obtain ⟨e2, _, _⟩ := matchFieldsTModulo_sound C rest σ₂ ts hts τ hτ2
          apply hne
          funext v
          by_cases hv : v ∈ pat.vars
          · obtain ⟨a₁, ha₁⟩ := Option.isSome_iff_exists.mp
              ((TreePat.inst_isSome σ₁ pat).mp (by rw [hu₁]; rfl) v hv)
            obtain ⟨a₂, ha₂⟩ := Option.isSome_iff_exists.mp
              ((TreePat.inst_isSome σ₂ pat).mp (by rw [hu₂]; rfl) v hv)
            have ht1 := e1 v a₁ ha₁
            have ht2 := e2 v a₂ ha₂
            rw [ha₁, ha₂, ← ht1, ht2]
          · rw [o1 v hv, o2 v hv]
      · simp

end

/-! ### `OccurrenceCommits.Sources.TermLayer` and `Matcher` modulo cancellation -/

/-- Denotational equivalence of `WFPlace`s modulo cancellation `C`.
When `C.Apart` holds, this coincides with `CancelEquiv C` on denoted terms. -/
def PlaceModuloEq [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) (C : CancelSpec H)
    (x y : WFPlace (termBindingSyntax H) Node) : Prop :=
  canonTerm C (denoteWF V b x) = canonTerm C (denoteWF V b y)

theorem placeModuloEq_equivalence [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) (C : CancelSpec H) :
    Equivalence (PlaceModuloEq V b C) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

theorem placeModuloEq_iff_cancelEquiv [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) {C : CancelSpec H} (hapart : C.Apart)
    (x y : WFPlace (termBindingSyntax H) Node) :
    PlaceModuloEq V b C x y ↔ CancelEquiv C (denoteWF V b x) (denoteWF V b y) :=
  (cancelEquiv_iff_canonTerm_eq hapart _ _).symm

/-- Denote a `WFPlace` substitution into canonical `Term H` values. -/
def denoteWFCanonSubst [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) (C : CancelSpec H)
    (σ : Subst Var (WFPlace (termBindingSyntax H) Node)) : Subst Var (Term H) :=
  fun v => (denoteWFSubst V b σ v).map (canonTerm C)

theorem substEquiv_placeModuloEq_iff [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) (C : CancelSpec H)
    {σ τ : Subst Var (WFPlace (termBindingSyntax H) Node)} :
    SubstEquiv (PlaceModuloEq V b C) σ τ ↔
      denoteWFCanonSubst V b C σ = denoteWFCanonSubst V b C τ := by
  constructor
  · intro h
    funext v
    rcases optionRel_iff.mp (h v) with ⟨h1, h2⟩ | ⟨x, y, h1, h2, hrel⟩
    · simp [denoteWFCanonSubst, denoteWFSubst, h1, h2]
    · simp [denoteWFCanonSubst, denoteWFSubst, h1, h2, PlaceModuloEq] at hrel ⊢; exact hrel
  · intro h v
    have hv := congrFun h v
    simp only [denoteWFCanonSubst, denoteWFSubst] at hv
    cases hx : σ v <;> cases hy : τ v <;> simp [hx, hy] at hv
    · exact Option.Rel.none
    · exact Option.Rel.some hv

/-- Project an optional denoted term back into `WFPlace` modulo `C`. -/
noncomputable def placeModuloInstTerm [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) (C : CancelSpec H)
    (mt : Option (Term H)) : Option (WFPlace (termBindingSyntax H) Node) :=
  @dite _ (∃ u : WFPlace (termBindingSyntax H) Node, ∃ t,
      mt = some t ∧ canonTerm C t = canonTerm C (denoteWF V b u))
    (Classical.propDecidable _)
    (fun h => some (Classical.choose h))
    (fun _ => none)

/-- Semantic instantiation of a `TreePat` into `WFPlace` modulo `C`. -/
noncomputable def placeModuloInst [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) (C : CancelSpec H)
    (σ : Subst Var (WFPlace (termBindingSyntax H) Node)) (pat : TreePat H Var) :
    Option (WFPlace (termBindingSyntax H) Node) :=
  placeModuloInstTerm V b C (pat.inst (denoteWFSubst V b σ))

/-- **`WFPlace`s modulo cancellation `C` form an `OccurrenceCommits.Sources.TermLayer`**. -/
noncomputable def placeModuloLayer (Var : Type) [DecidableEq Var] [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) (C : CancelSpec H) :
    TermLayer Var (WFPlace (termBindingSyntax H) Node) (TreePat H Var) where
  E := PlaceModuloEq V b C
  equivalence := placeModuloEq_equivalence V b C
  vars := TreePat.vars
  inst := placeModuloInst V b C
  inst_bound := by
    intro σ pat hsome v hv
    unfold placeModuloInst placeModuloInstTerm at hsome
    split at hsome
    · rename_i hex
      obtain ⟨_, t, ht, _⟩ := hex
      have hb := (TreePat.inst_isSome (denoteWFSubst V b σ) pat).mp (by rw [ht]; rfl) v hv
      simp only [denoteWFSubst, Option.isSome_map] at hb
      exact hb
    · cases hsome
  inst_local := by
    intro σ τ pat hsame
    have hinst : pat.inst (denoteWFSubst V b σ) = pat.inst (denoteWFSubst V b τ) :=
      TreePat.inst_local _ _ pat fun v hv => by simp [denoteWFSubst, hsame v hv]
    exact congrArg (placeModuloInstTerm V b C) hinst
  inst_congr := by
    intro σ τ pat hrel
    have hcongr := canonTerm_inst_congr C (denoteWFSubst V b σ) (denoteWFSubst V b τ) pat
      (fun v hv => by
        rcases optionRel_iff.mp (hrel v hv) with ⟨h1, h2⟩ | ⟨x, y, h1, h2, he⟩
        · simp [denoteWFSubst, h1, h2]
        · simp only [denoteWFSubst, h1, h2, Option.map_some]
          exact Option.Rel.some he)
    change Option.Rel (PlaceModuloEq V b C)
      (placeModuloInstTerm V b C (pat.inst (denoteWFSubst V b σ)))
      (placeModuloInstTerm V b C (pat.inst (denoteWFSubst V b τ)))
    cases h1 : pat.inst (denoteWFSubst V b σ) <;> cases h2 : pat.inst (denoteWFSubst V b τ) <;>
      rw [h1, h2] at hcongr
    · unfold placeModuloInstTerm
      simp only [reduceCtorEq, false_and, exists_false, ↓reduceDIte]
      exact Option.Rel.none
    · cases hcongr
    · cases hcongr
    · cases hcongr with
      | some hcan =>
        rename_i t₁ t₂
        unfold placeModuloInstTerm
        split_ifs with hex1 hex2 hex2
        · apply Option.Rel.some
          obtain ⟨_, hEq1, hu1⟩ := Classical.choose_spec hex1
          obtain ⟨_, hEq2, hu2⟩ := Classical.choose_spec hex2
          cases hEq1; cases hEq2
          exact hu1.symm.trans (hcan.trans hu2)
        · exfalso
          obtain ⟨u, _, hEq1, hu1⟩ := hex1
          cases hEq1
          exact hex2 ⟨u, t₂, rfl, hcan.symm.trans hu1⟩
        · exfalso
          obtain ⟨u, _, hEq2, hu2⟩ := hex2
          cases hEq2
          exact hex1 ⟨u, t₁, rfl, hcan.trans hu2⟩
        · exact Option.Rel.none

theorem placeModuloLayer_solves_iff [DecidableEq Var] [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) (C : CancelSpec H)
    (σ : Subst Var (WFPlace (termBindingSyntax H) Node)) (pat : TreePat H Var)
    (t : WFPlace (termBindingSyntax H) Node) :
    (placeModuloLayer Var V b C).Solves σ pat t ↔
      ∃ u, pat.inst (denoteWFSubst V b σ) = some u ∧
        canonTerm C u = canonTerm C (denoteWF V b t) := by
  constructor
  · rintro ⟨w, hinst, heq⟩
    change placeModuloInstTerm V b C (pat.inst (denoteWFSubst V b σ)) = some w at hinst
    unfold placeModuloInstTerm at hinst
    split at hinst
    · rename_i hex
      cases hinst
      obtain ⟨u, hu, hcu⟩ := Classical.choose_spec hex
      exact ⟨u, hu, hcu.trans (show canonTerm C _ = canonTerm C _ from heq)⟩
    · cases hinst
  · rintro ⟨u, hu, hcu⟩
    have hex : ∃ u' : WFPlace (termBindingSyntax H) Node, ∃ t',
        pat.inst (denoteWFSubst V b σ) = some t' ∧
        canonTerm C t' = canonTerm C (denoteWF V b u') := ⟨t, u, hu, hcu⟩
    refine ⟨Classical.choose hex, ?_, ?_⟩
    · change placeModuloInstTerm V b C (pat.inst (denoteWFSubst V b σ)) = some (Classical.choose hex)
      unfold placeModuloInstTerm
      rw [dite_eq_left hex]
    · obtain ⟨u', hu', hcu'⟩ := Classical.choose_spec hex
      have heq' : u = u' := Option.some.inj (hu.symm.trans hu')
      subst heq'
      exact hcu'.symm.trans hcu

/-- Computable zero-materialization `Sources.Matcher` modulo cancellation `C`
over `WFPlace`. -/
def placeModuloMatcher [DecidableEq Var] [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) (C : CancelSpec H) :
    Matcher Var (WFPlace (termBindingSyntax H) Node) (TreePat H Var) :=
  fun pat σ t =>
    (matchPlaceModulo V b C t.depth pat (forgetWF σ) t.place).attach.map fun ⟨τ, hτ⟩ =>
      attachWF τ
        (matchPlaceModulo_wf V b C t.depth pat (forgetWF σ) t.place (forgetWF_wf σ) t.wf τ hτ)
        (substWellShaped_term τ)

theorem placeModuloMatcher_map_denote [DecidableEq Var] [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) (C : CancelSpec H)
    (pat : TreePat H Var) (σ : Subst Var (WFPlace (termBindingSyntax H) Node))
    (t : WFPlace (termBindingSyntax H) Node) :
    (placeModuloMatcher V b C pat σ t).map (denoteWFCanonSubst V b C) =
      matchTModulo C pat (denoteWFCanonSubst V b C σ) (canonTerm C (denoteWF V b t)) := by
  unfold placeModuloMatcher
  rw [List.map_map]
  have hfn : (fun x : { τ // τ ∈ matchPlaceModulo V b C t.depth pat (forgetWF σ) t.place } =>
      denoteWFCanonSubst V b C (attachWF x.1
        (matchPlaceModulo_wf V b C t.depth pat (forgetWF σ) t.place (forgetWF_wf σ) t.wf x.1 x.2)
        (substWellShaped_term x.1))) =
      fun x => denoteCanonSubst V b C x.1 := by
    funext ⟨τ, _⟩
    funext v
    simp only [denoteWFCanonSubst, denoteCanonSubst, denoteWFSubst_attachWF]
  have hmap : (matchPlaceModulo V b C t.depth pat (forgetWF σ) t.place).attach.map
      (fun x => denoteCanonSubst V b C x.1) =
      (matchPlaceModulo V b C t.depth pat (forgetWF σ) t.place).map (denoteCanonSubst V b C) := by
    induction matchPlaceModulo V b C t.depth pat (forgetWF σ) t.place with
    | nil => rfl
    | cons a as ih => simp [List.attach_cons, List.map_map, Function.comp_def, ih]
  change ((matchPlaceModulo V b C t.depth pat (forgetWF σ) t.place).attach.map _) = _
  rw [show (denoteWFCanonSubst V b C ∘ fun x : { τ // τ ∈ matchPlaceModulo V b C t.depth pat (forgetWF σ) t.place } =>
        attachWF x.1
          (matchPlaceModulo_wf V b C t.depth pat (forgetWF σ) t.place (forgetWF_wf σ) t.wf x.1 x.2)
          (substWellShaped_term x.1)) =
      (fun x => denoteCanonSubst V b C x.1) from hfn]
  rw [hmap]
  have hcomm := matchPlaceModulo_commutes V b C t.depth pat (forgetWF σ) t.place (forgetWF_wf σ) t.wf
  have hσ : denoteCanonSubst V b C (forgetWF σ) = denoteWFCanonSubst V b C σ := by
    funext v
    simp [denoteCanonSubst, denoteWFCanonSubst, denoteSubst_forgetWF]
  rw [hσ] at hcomm
  exact hcomm

theorem placeModuloMatcher_sound [DecidableEq Var] [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) (C : CancelSpec H) :
    Matcher.Sound (placeModuloLayer Var V b C) (placeModuloMatcher (Var := Var) V b C) := by
  intro pat σ t τ hmem
  have hmemT : denoteWFCanonSubst V b C τ ∈
      matchTModulo C pat (denoteWFCanonSubst V b C σ) (canonTerm C (denoteWF V b t)) := by
    rw [← placeModuloMatcher_map_denote]
    exact List.mem_map_of_mem hmem
  obtain ⟨_, _, u_c, hu_c, hcu_c⟩ :=
    matchTModulo_sound C pat (denoteWFCanonSubst V b C σ) (canonTerm C (denoteWF V b t))
      (settled_canonTerm C _) (denoteWFCanonSubst V b C τ) hmemT
  have hcongr := canonTerm_inst_congr C (denoteWFSubst V b τ) (denoteWFCanonSubst V b C τ) pat
    fun v _ => by
      simp only [denoteWFCanonSubst]
      cases denoteWFSubst V b τ v with
      | none => exact Option.Rel.none
      | some w => exact Option.Rel.some (canonTerm_idemp C w).symm
  rw [hu_c] at hcongr
  have hsolves : ∃ u, pat.inst (denoteWFSubst V b τ) = some u ∧
      canonTerm C u = canonTerm C (denoteWF V b t) := by
    rcases optionRel_iff.mp hcongr with ⟨_, h2⟩ | ⟨u, u', hu, h2, hcu⟩
    · cases h2
    · cases h2
      exact ⟨u, hu, hcu.trans hcu_c⟩
  simp only [placeModuloMatcher, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hmem
  obtain ⟨τ₀, hτ₀, rfl⟩ := hmem
  obtain ⟨hext, honly⟩ := matchPlaceModulo_extends_only V b C t.depth pat (forgetWF σ) t.place τ₀ hτ₀
  exact ⟨extends_attachWF _ _ hext, fun v hnot => only_attachWF _ _ (honly v hnot),
    (placeModuloLayer_solves_iff V b C _ pat t).mpr hsolves⟩

theorem placeModuloMatcher_complete [DecidableEq Var] [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) (C : CancelSpec H) :
    Matcher.Complete (placeModuloLayer Var V b C) (placeModuloMatcher (Var := Var) V b C) := by
  intro pat σ σ' t τ' hsame hstep
  have hσeq : denoteWFCanonSubst V b C σ = denoteWFCanonSubst V b C σ' :=
    (substEquiv_placeModuloEq_iff V b C).mp hsame
  obtain ⟨u, hu, hcu⟩ := (placeModuloLayer_solves_iff V b C τ' pat t).mp hstep.solves
  have hcongr := canonTerm_inst_congr C (denoteWFSubst V b τ') (denoteWFCanonSubst V b C τ') pat
    fun v _ => by
      simp only [denoteWFCanonSubst]
      cases denoteWFSubst V b τ' v with
      | none => exact Option.Rel.none
      | some w => exact Option.Rel.some (canonTerm_idemp C w).symm
  rw [hu] at hcongr
  rcases optionRel_iff.mp hcongr with ⟨h1, _⟩ | ⟨u₁, u₂, h1, h2, hcu12⟩
  · cases h1
  · cases h1
    have hτ'_settled : SubstSettled C (denoteWFCanonSubst V b C τ') := by
      intro v w hw
      simp only [denoteWFCanonSubst, Option.map_eq_some_iff] at hw
      obtain ⟨w₀, _, rfl⟩ := hw
      exact settled_canonTerm C w₀
    have hext : Extends (denoteWFCanonSubst V b C σ') (denoteWFCanonSubst V b C τ') := by
      intro v w hw
      simp only [denoteWFCanonSubst, denoteWFSubst, Option.map_map, Option.map_eq_some_iff] at hw ⊢
      obtain ⟨x, hx, rfl⟩ := hw
      exact ⟨x, hstep.extends_ v x hx, rfl⟩
    have honly : ∀ v, v ∉ pat.vars →
        denoteWFCanonSubst V b C τ' v = denoteWFCanonSubst V b C σ' v := by
      intro v hnot
      simp [denoteWFCanonSubst, denoteWFSubst, hstep.only v hnot]
    have hT := matchTModulo_complete C pat (denoteWFCanonSubst V b C σ')
      (denoteWFCanonSubst V b C τ') (canonTerm C (denoteWF V b t))
      hτ'_settled (settled_canonTerm C _) hext honly ⟨u₂, h2, hcu12.symm.trans hcu⟩
    rw [← hσeq, ← placeModuloMatcher_map_denote] at hT
    obtain ⟨τ, hτ, hden⟩ := List.mem_map.mp hT
    exact ⟨τ, hτ, (substEquiv_placeModuloEq_iff V b C).mpr hden⟩

theorem placeModuloMatcher_minimal [DecidableEq Var] [DecidableEq H]
    (V : Backing (termBindingSyntax H) B Node) (b : B) {C : CancelSpec H}
    (hnodup : C.pairs.Nodup) :
    Matcher.Minimal (placeModuloLayer Var V b C) (placeModuloMatcher (Var := Var) V b C) := by
  intro pat σ t
  have hnd : ((placeModuloMatcher V b C pat σ t).map (denoteWFCanonSubst V b C)).Nodup := by
    rw [placeModuloMatcher_map_denote]
    exact matchTModulo_nodup C hnodup pat (denoteWFCanonSubst V b C σ)
      (canonTerm C (denoteWF V b t)) (settled_canonTerm C _)
  have hpw := List.pairwise_map.mp hnd
  refine hpw.imp ?_
  intro τ₁ τ₂ hne hequiv
  exact hne ((substEquiv_placeModuloEq_iff V b C).mp hequiv)

/-! ### Correspondence with `ConstructorLaws.Laws.matchModulo` on the 0-binder fragment -/

section ConstructorLawsBridge

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.GSLT.LanguageDef.ConstructorLaws

/-- Extract the unary cancellation pairs of a `ConstructorLaws.Laws`. -/
def cancelSpecOfLaws (laws : Laws) : CancelSpec String := ⟨laws.cancels⟩

mutual
  /-- Predicate picking out 0-binder (first-order) `Term String`s. -/
  def TermZeroBinder : Term String → Prop
    | .idx _ => True
    | .node _ fs => FieldsZeroBinder fs

  def FieldsZeroBinder : Fields String → Prop
    | .nil => True
    | .cons k t rest => k = 0 ∧ TermZeroBinder t ∧ FieldsZeroBinder rest
end

mutual
  /-- Predicate picking out 0-binder `TreePat String String`s. -/
  def TreePatZeroBinder : TreePat String String → Prop
    | .mvar _ => True
    | .idx _ => True
    | .node _ fs => TreePatFieldsZeroBinder fs

  def TreePatFieldsZeroBinder : TreePatFields String String → Prop
    | .nil => True
    | .cons k p rest => k = 0 ∧ TreePatZeroBinder p ∧ TreePatFieldsZeroBinder rest
end

mutual
  /-- Embed a 0-binder `Term String` into `OSLF.MeTTaIL.Syntax.Pattern`. -/
  def abtToPattern : Term String → Pattern
    | .idx i => .bvar i
    | .node h fs => .apply h (fieldsToPatternList fs)

  def fieldsToPatternList : Fields String → List Pattern
    | .nil => []
    | .cons _ t rest => abtToPattern t :: fieldsToPatternList rest
end

mutual
  /-- Embed a 0-binder `TreePat String String` into `OSLF.MeTTaIL.Syntax.Pattern`. -/
  def treePatToPattern : TreePat String String → Pattern
    | .mvar v => .fvar v
    | .idx i => .bvar i
    | .node h fs => .apply h (treePatFieldsToPatternList fs)

  def treePatFieldsToPatternList : TreePatFields String String → List Pattern
    | .nil => []
    | .cons _ p rest => treePatToPattern p :: treePatFieldsToPatternList rest
end

mutual
  theorem abtToPattern_injective : ∀ {s t : Term String},
      TermZeroBinder s → TermZeroBinder t → abtToPattern s = abtToPattern t → s = t
    | .idx i, .idx j, _, _, h => by cases h; rfl
    | .idx _, .node _ _, _, _, h => by cases h
    | .node _ _, .idx _, _, _, h => by cases h
    | .node h₁ fs₁, .node h₂ fs₂, hzb1, hzb2, h => by
      simp only [abtToPattern, Pattern.apply.injEq] at h
      exact congrArg₂ Term.node h.1 (fieldsToPatternList_injective hzb1 hzb2 h.2)

  theorem fieldsToPatternList_injective : ∀ {fs gs : Fields String},
      FieldsZeroBinder fs → FieldsZeroBinder gs →
      fieldsToPatternList fs = fieldsToPatternList gs → fs = gs
    | .nil, .nil, _, _, _ => rfl
    | .nil, .cons _ _ _, _, _, h => by cases h
    | .cons _ _ _, .nil, _, _, h => by cases h
    | .cons k₁ t₁ r₁, .cons k₂ t₂ r₂, hzb1, hzb2, h => by
      obtain ⟨rfl, ht₁, hr₁⟩ := hzb1
      obtain ⟨rfl, ht₂, hr₂⟩ := hzb2
      simp only [fieldsToPatternList, List.cons.injEq] at h
      rw [abtToPattern_injective ht₁ ht₂ h.1, fieldsToPatternList_injective hr₁ hr₂ h.2]
end

mutual
  theorem canonTerm_zeroBinder (C : CancelSpec String) :
      ∀ {t : Term String}, TermZeroBinder t → TermZeroBinder (canonTerm C t)
    | .idx _, _ => trivial
    | .node h fs, hzb => by
      simp only [canonTerm]
      have hfs := canonFields_zeroBinder C hzb
      rcases cancelTerm_cases C h (canonFields C fs) with ⟨_, _, hshape, _, hres⟩ | hres
      · rw [hres]
        rw [hshape] at hfs
        exact hfs.2.1.2.1
      · rw [hres]; exact hfs

  theorem canonFields_zeroBinder (C : CancelSpec String) :
      ∀ {fs : Fields String}, FieldsZeroBinder fs → FieldsZeroBinder (canonFields C fs)
    | .nil, _ => trivial
    | .cons _ _ _, ⟨hk, ht, hr⟩ =>
      ⟨hk, canonTerm_zeroBinder C ht, canonFields_zeroBinder C hr⟩
end

theorem laws_cancel_abtToPattern (laws : Laws) (h : String) {fs : Fields String}
    (hzb : FieldsZeroBinder fs) :
    laws.cancel h (fieldsToPatternList fs) =
      abtToPattern (cancelTerm (cancelSpecOfLaws laws) h fs) := by
  cases fs with
  | nil => rfl
  | cons k t rest =>
    obtain ⟨rfl, ht, hrest⟩ := hzb
    cases rest with
    | cons _ _ _ => simp [fieldsToPatternList, abtToPattern, Laws.cancel, cancelTerm]
    | nil =>
      cases t with
      | idx _ => rfl
      | node h' inner =>
        cases inner with
        | nil => rfl
        | cons k' x rest' =>
          obtain ⟨rfl, _, _⟩ := ht
          cases rest' with
          | cons _ _ _ => simp [fieldsToPatternList, abtToPattern, Laws.cancel, cancelTerm]
          | nil =>
            simp only [fieldsToPatternList, abtToPattern, Laws.cancel, cancelTerm,
              cancelSpecOfLaws]
            by_cases hm : (h, h') ∈ laws.cancels <;> simp [hm, abtToPattern, fieldsToPatternList]

/-- **Exact canonicalization agreement with `ConstructorLaws.Laws.canonical`**
on the 0-binder collection-free fragment. -/
theorem laws_canonical_abtToPattern (laws : Laws) :
    ∀ {t : Term String}, TermZeroBinder t →
      laws.canonical (abtToPattern t) = abtToPattern (canonTerm (cancelSpecOfLaws laws) t)
  | .idx _, _ => rfl
  | .node h fs, hzb => by
    simp only [abtToPattern, canonical_apply, canonTerm]
    let rec mapFields : ∀ {gs : Fields String}, FieldsZeroBinder gs →
        (fieldsToPatternList gs).map laws.canonical =
          fieldsToPatternList (canonFields (cancelSpecOfLaws laws) gs)
      | .nil, _ => rfl
      | .cons _ u rest, hgs => by
        obtain ⟨rfl, hu, hr⟩ := hgs
        simp only [fieldsToPatternList, List.map_cons, canonFields,
          laws_canonical_abtToPattern laws hu, mapFields hr]
    rw [mapFields hzb, laws_cancel_abtToPattern laws h (canonFields_zeroBinder _ hzb)]

/-- Agreement between a `ConstructorLaws` binding list `bs` and a `Term String`
substitution `σ` via `abtToPattern`. -/
def BindingsMatchesSubst (bs : Bindings) (σ : Subst String (Term String)) : Prop :=
  (bs.map Prod.fst).Nodup ∧ ∀ v, bs.lookup v = (σ v).map abtToPattern

private theorem lookup_cons_ne {k v : String} {p : Pattern} {bs : Bindings} (hne : k ≠ v) :
    Bindings.lookup ((k, p) :: bs) v = Bindings.lookup bs v := by
  simp [Bindings.lookup, beq_eq_false_iff_ne.mpr hne]

private theorem lookup_cons_eq {v : String} {p : Pattern} {bs : Bindings} :
    Bindings.lookup ((v, p) :: bs) v = some p := by
  simp [Bindings.lookup]

private theorem lookup_eq_none_of_notMem {bs : Bindings} {v : String} (h : v ∉ bs.map Prod.fst) :
    bs.lookup v = none := by
  induction bs with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨k, p⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [lookup_cons_ne (Ne.symm h.1)]
    exact ih h.2

private theorem mergeBindings_nil (b : Bindings) : mergeBindings b [] = some b := rfl

private theorem mergeBindings_cons (b1 : Bindings) (k : String) (p : Pattern) (rest : Bindings) :
    mergeBindings b1 ((k, p) :: rest) =
      match b1.find? (·.1 == k) with
      | none => mergeBindings ((k, p) :: b1) rest
      | some (_, existing) => if existing == p then mergeBindings b1 rest else none := by
  simp only [mergeBindings, List.foldlM_cons]
  cases b1.find? (·.1 == k) with
  | none => rfl
  | some hit =>
    rcases hit with ⟨_, existing⟩
    dsimp only
    split <;> rfl

private theorem mergeBindings_spec : ∀ (b2 b1 : Bindings),
    (b1.map Prod.fst).Nodup → (b2.map Prod.fst).Nodup →
    (∀ b3, mergeBindings b1 b2 = some b3 →
      (b3.map Prod.fst).Nodup ∧
      (∀ v p1 p2, b1.lookup v = some p1 → b2.lookup v = some p2 → p1 = p2) ∧
      (∀ v, b3.lookup v = (b1.lookup v).or (b2.lookup v))) ∧
    ((∀ v p1 p2, b1.lookup v = some p1 → b2.lookup v = some p2 → p1 = p2) →
      ∃ b3, mergeBindings b1 b2 = some b3)
  | [], b1, h1, _ => by
    refine ⟨fun b3 h => ?_, fun _ => ⟨b1, rfl⟩⟩
    rw [mergeBindings_nil, Option.some.injEq] at h
    subst h
    refine ⟨h1, (fun _ _ _ _ h2 => by cases h2), (fun v => ?_)⟩
    simp [Bindings.lookup]
  | (k, p) :: rest, b1, h1, h2 => by
    simp only [List.map_cons, List.nodup_cons] at h2
    obtain ⟨hknot, h2'⟩ := h2
    have hrest_k : Bindings.lookup rest k = none := lookup_eq_none_of_notMem hknot
    constructor
    · intro b3 hm
      rw [mergeBindings_cons] at hm
      cases hf : b1.find? (·.1 == k) with
      | none =>
        rw [hf] at hm
        have hb1k : b1.lookup k = none := by simp [Bindings.lookup, hf]
        have h1' : (((k, p) :: b1).map Prod.fst).Nodup := by
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hmem => ?_, h1⟩
          obtain ⟨⟨k', p'⟩, hmem', rfl⟩ := List.mem_map.mp hmem
          have := List.find?_eq_none.mp hf (k', p') hmem'
          simp at this
        obtain ⟨h3nd, hagree, hlook⟩ := (mergeBindings_spec rest ((k, p) :: b1) h1' h2').1 b3 hm
        refine ⟨h3nd, ?_, ?_⟩
        · intro v p1 p2 hv1 hv2
          by_cases hkv : k = v
          · subst hkv; rw [hb1k] at hv1; cases hv1
          · rw [lookup_cons_ne hkv] at hv2
            exact hagree v p1 p2 (by rw [lookup_cons_ne hkv]; exact hv1) hv2
        · intro v
          rw [hlook v]
          by_cases hkv : k = v
          · subst hkv; rw [lookup_cons_eq, hb1k, lookup_cons_eq, hrest_k]; rfl
          · rw [lookup_cons_ne hkv, lookup_cons_ne hkv]
      | some hit =>
        rw [hf] at hm
        have hb1k : b1.lookup k = some hit.2 := by simp [Bindings.lookup, hf]
        simp only at hm
        split at hm
        · rename_i hpeq
          have hp_eq : hit.2 = p := by simpa using hpeq
          obtain ⟨h3nd, hagree, hlook⟩ := (mergeBindings_spec rest b1 h1 h2').1 b3 hm
          refine ⟨h3nd, ?_, ?_⟩
          · intro v p1 p2 hv1 hv2
            by_cases hkv : k = v
            · subst hkv
              rw [hb1k] at hv1; rw [lookup_cons_eq] at hv2
              cases hv1; cases hv2; exact hp_eq
            · rw [lookup_cons_ne hkv] at hv2
              exact hagree v p1 p2 hv1 hv2
          · intro v
            rw [hlook v]
            by_cases hkv : k = v
            · subst hkv; rw [hb1k, lookup_cons_eq]; rfl
            · rw [lookup_cons_ne hkv]
        · cases hm
    · intro hcompat
      rw [mergeBindings_cons]
      cases hf : b1.find? (·.1 == k) with
      | none =>
        have h1' : (((k, p) :: b1).map Prod.fst).Nodup := by
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hmem => ?_, h1⟩
          obtain ⟨⟨k', p'⟩, hmem', rfl⟩ := List.mem_map.mp hmem
          have := List.find?_eq_none.mp hf (k', p') hmem'
          simp at this
        refine (mergeBindings_spec rest ((k, p) :: b1) h1' h2').2 fun v p1 p2 hv1 hv2 => ?_
        by_cases hkv : k = v
        · subst hkv; rw [hrest_k] at hv2; cases hv2
        · rw [lookup_cons_ne hkv] at hv1
          exact hcompat v p1 p2 hv1 (by rw [lookup_cons_ne hkv]; exact hv2)
      | some hit =>
        have hb1k : b1.lookup k = some hit.2 := by simp [Bindings.lookup, hf]
        have hp_eq : hit.2 = p := hcompat k hit.2 p hb1k lookup_cons_eq
        simp only [hp_eq, beq_self_eq_true, ite_true]
        refine (mergeBindings_spec rest b1 h1 h2').2 fun v p1 p2 hv1 hv2 => ?_
        by_cases hkv : k = v
        · subst hkv; rw [hrest_k] at hv2; cases hv2
        · exact hcompat v p1 p2 hv1 (by rw [lookup_cons_ne hkv]; exact hv2)

mutual
  private theorem matchTModulo_settled {C : CancelSpec String} :
      ∀ (pat : TreePat String String) (σ : Subst String (Term String)) (t : Term String),
        SubstSettled C σ → SettledTerm C t →
        ∀ τ ∈ matchTModulo C pat σ t, SubstSettled C τ
    | .mvar v, σ, t, hσ, ht, τ, hmem => by
      simp only [matchTModulo] at hmem
      cases hv : σ v with
      | some u =>
        simp only [hv] at hmem
        split at hmem
        · cases List.mem_singleton.mp hmem; exact hσ
        · cases hmem
      | none =>
        simp only [hv] at hmem
        cases List.mem_singleton.mp hmem
        intro w a ha
        by_cases hw : w = v
        · subst hw; simp at ha; subst ha; exact ht
        · rw [Function.update_of_ne hw] at ha; exact hσ w a ha
    | .idx n, σ, t, hσ, _, τ, hmem => by
      simp only [matchTModulo] at hmem
      split at hmem
      · cases List.mem_singleton.mp hmem; exact hσ
      · cases hmem
    | .node h ps, σ, t, hσ, ht, τ, hmem => by
      simp only [matchTModulo_node, List.mem_append] at hmem
      rcases hmem with hdir | hwrap
      · cases t with
        | idx _ => cases hdir
        | node h' fs =>
          dsimp only at hdir
          split at hdir
          · cases ht with
            | node _ hfs _ => exact matchFieldsTModulo_settled ps σ fs hσ hfs τ hdir
          · cases hdir
      · cases ps with
        | nil => cases hwrap
        | cons k subpat rest =>
          cases k with
          | succ _ => cases hwrap
          | zero =>
            cases rest with
            | cons _ _ _ => cases hwrap
            | nil =>
              simp only [List.mem_flatMap] at hwrap
              obtain ⟨pr, _, hmem'⟩ := hwrap
              split at hmem'
              · rename_i hc
                exact matchTModulo_settled subpat σ (.node pr.2 (.cons 0 t .nil)) hσ
                  (.node pr.2 (.cons 0 ht .nil) hc.2) τ hmem'
              · cases hmem'

  private theorem matchFieldsTModulo_settled {C : CancelSpec String} :
      ∀ (ps : TreePatFields String String) (σ : Subst String (Term String)) (fs : Fields String),
        SubstSettled C σ → SettledFields C fs →
        ∀ τ ∈ matchFieldsTModulo C ps σ fs, SubstSettled C τ
    | .nil, σ, .nil, hσ, _, τ, hmem => by
      simp only [matchFieldsTModulo, List.mem_singleton] at hmem; subst hmem; exact hσ
    | .nil, _, .cons _ _ _, _, _, _, hmem => by simp [matchFieldsTModulo] at hmem
    | .cons _ _ _, _, .nil, _, _, _, hmem => by simp [matchFieldsTModulo] at hmem
    | .cons k pat rest, σ, .cons k' t ts, hσ, hfs, τ, hmem => by
      simp only [matchFieldsTModulo] at hmem
      split at hmem
      · cases hfs with
        | cons _ ht hts =>
          simp only [List.mem_flatMap] at hmem
          obtain ⟨σ', h1, h2⟩ := hmem
          exact matchFieldsTModulo_settled rest σ' ts
            (matchTModulo_settled pat σ t hσ ht σ' h1) hts τ h2
      · cases hmem
end

def SubstZeroBinder (σ : Subst String (Term String)) : Prop :=
  ∀ v t, σ v = some t → TermZeroBinder t

mutual
  private theorem matchTModulo_zeroBinder {C : CancelSpec String} :
      ∀ (pat : TreePat String String) (σ : Subst String (Term String)) (t : Term String),
        SubstZeroBinder σ → TermZeroBinder t →
        ∀ τ ∈ matchTModulo C pat σ t, SubstZeroBinder τ
    | .mvar v, σ, t, hσ, ht, τ, hmem => by
      simp only [matchTModulo] at hmem
      cases hv : σ v with
      | some u =>
        simp only [hv] at hmem
        split at hmem
        · cases List.mem_singleton.mp hmem; exact hσ
        · cases hmem
      | none =>
        simp only [hv] at hmem
        cases List.mem_singleton.mp hmem
        intro w a ha
        by_cases hw : w = v
        · subst hw; simp at ha; subst ha; exact ht
        · rw [Function.update_of_ne hw] at ha; exact hσ w a ha
    | .idx n, σ, t, hσ, _, τ, hmem => by
      simp only [matchTModulo] at hmem
      split at hmem
      · cases List.mem_singleton.mp hmem; exact hσ
      · cases hmem
    | .node h ps, σ, t, hσ, ht, τ, hmem => by
      simp only [matchTModulo_node, List.mem_append] at hmem
      rcases hmem with hdir | hwrap
      · cases t with
        | idx _ => cases hdir
        | node h' fs =>
          dsimp only at hdir
          split at hdir
          · exact matchFieldsTModulo_zeroBinder ps σ fs hσ ht τ hdir
          · cases hdir
      · cases ps with
        | nil => cases hwrap
        | cons k subpat rest =>
          cases k with
          | succ _ => cases hwrap
          | zero =>
            cases rest with
            | cons _ _ _ => cases hwrap
            | nil =>
              simp only [List.mem_flatMap] at hwrap
              obtain ⟨pr, _, hmem'⟩ := hwrap
              split at hmem'
              · exact matchTModulo_zeroBinder subpat σ (.node pr.2 (.cons 0 t .nil)) hσ
                  ⟨rfl, ht, trivial⟩ τ hmem'
              · cases hmem'

  private theorem matchFieldsTModulo_zeroBinder {C : CancelSpec String} :
      ∀ (ps : TreePatFields String String) (σ : Subst String (Term String)) (fs : Fields String),
        SubstZeroBinder σ → FieldsZeroBinder fs →
        ∀ τ ∈ matchFieldsTModulo C ps σ fs, SubstZeroBinder τ
    | .nil, σ, .nil, hσ, _, τ, hmem => by
      simp only [matchFieldsTModulo, List.mem_singleton] at hmem; subst hmem; exact hσ
    | .nil, _, .cons _ _ _, _, _, _, hmem => by simp [matchFieldsTModulo] at hmem
    | .cons _ _ _, _, .nil, _, _, _, hmem => by simp [matchFieldsTModulo] at hmem
    | .cons k pat rest, σ, .cons k' t ts, hσ, ⟨_, ht, hts⟩, τ, hmem => by
      simp only [matchFieldsTModulo] at hmem
      split at hmem
      · simp only [List.mem_flatMap] at hmem
        obtain ⟨σ', h1, h2⟩ := hmem
        exact matchFieldsTModulo_zeroBinder rest σ' ts
          (matchTModulo_zeroBinder pat σ t hσ ht σ' h1) hts τ h2
      · cases hmem
end

private theorem matchFieldsTModulo_split {C : CancelSpec String}
    {ps : TreePatFields String String} {σ τ : Subst String (Term String)} {fs : Fields String}
    (hσ : SubstSettled C σ) (hfs : SettledFields C fs) :
    τ ∈ matchFieldsTModulo C ps σ fs ↔
      ∃ τ₀ ∈ matchFieldsTModulo C ps (fun _ => none) fs,
        (∀ v a b, σ v = some a → τ₀ v = some b → a = b) ∧
        (∀ v, τ v = (σ v).or (τ₀ v)) := by
  constructor
  · intro hmem
    obtain ⟨hext, honly, us, hus, hcus⟩ := matchFieldsTModulo_sound C ps σ fs hfs τ hmem
    have hτ_settled := matchFieldsTModulo_settled ps σ fs hσ hfs τ hmem
    let τ₀ : Subst String (Term String) := fun v => if v ∈ ps.vars then τ v else none
    have hτ₀_settled : SubstSettled C τ₀ := by
      intro v a ha
      simp only [τ₀] at ha
      split_ifs at ha with hv
      exact hτ_settled v a ha
    have hτ₀_mem : τ₀ ∈ matchFieldsTModulo C ps (fun _ => none) fs := by
      refine matchFieldsTModulo_complete C ps (fun _ => none) τ₀ fs hτ₀_settled hfs
        (fun _ _ h => nomatch h) (fun v hnot => by simp [τ₀, hnot]) ⟨us, ?_, hcus⟩
      rw [← hus]
      exact TreePatFields.inst_local τ₀ τ ps fun v hv => by simp [τ₀, hv]
    refine ⟨τ₀, hτ₀_mem, ?_, ?_⟩
    · intro v a b ha hb
      simp only [τ₀] at hb
      split_ifs at hb with hv
      have hτa := hext v a ha
      rw [hτa] at hb
      exact Option.some.inj hb
    · intro v
      cases hσv : σ v with
      | some a =>
        simp only [Option.some_or]
        exact hext v a hσv
      | none =>
        simp only [Option.none_or, τ₀]
        split_ifs with hv
        · rfl
        · rw [honly v hv, hσv]
  · rintro ⟨τ₀, hmem₀, hcompat, hor⟩
    obtain ⟨_, honly₀, us, hus, hcus⟩ :=
      matchFieldsTModulo_sound C ps (fun _ => none) fs hfs τ₀ hmem₀
    have hτ₀_settled := matchFieldsTModulo_settled ps (fun _ => none) fs (fun _ _ h => nomatch h) hfs τ₀ hmem₀
    have hτ_settled : SubstSettled C τ := by
      intro v a ha
      rw [hor v] at ha
      cases hσv : σ v with
      | some x =>
        rw [hσv, Option.some_or] at ha
        cases ha; exact hσ v a hσv
      | none =>
        rw [hσv, Option.none_or] at ha
        exact hτ₀_settled v a ha
    refine matchFieldsTModulo_complete C ps σ τ fs hτ_settled hfs ?_ ?_ ⟨us, ?_, hcus⟩
    · intro v a ha
      rw [hor v, ha, Option.some_or]
    · intro v hnot
      rw [hor v, honly₀ v hnot, Option.or_none]
    · rw [← hus]
      refine TreePatFields.inst_local τ τ₀ ps fun v hv => ?_
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
        ((TreePatFields.inst_isSome τ₀ ps).mp (by rw [hus]; rfl) v hv)
      rw [hor v, hb]
      cases hσv : σ v with
      | none => rfl
      | some a =>
        rw [Option.some_or, hcompat v a b hσv hb]

mutual

  /-- **Exact correspondence between `ConstructorLaws.Laws.matchModulo` and
  `matchTModulo`** on the 0-binder collection-free `Pattern` fragment. -/
  theorem matchModulo_iff_matchTModulo (laws : Laws) :
      ∀ (pat : TreePat String String) (t : Term String),
        TreePatZeroBinder pat → TermZeroBinder t → SettledTerm (cancelSpecOfLaws laws) t →
        (∀ bs ∈ laws.matchModulo (treePatToPattern pat) (abtToPattern t),
          ∃ τ ∈ matchTModulo (cancelSpecOfLaws laws) pat (fun _ => none) t,
            BindingsMatchesSubst bs τ) ∧
        (∀ τ ∈ matchTModulo (cancelSpecOfLaws laws) pat (fun _ => none) t,
          ∃ bs ∈ laws.matchModulo (treePatToPattern pat) (abtToPattern t),
            BindingsMatchesSubst bs τ)
    | .idx n, t, _, _, _ => by
      simp only [treePatToPattern, Laws.matchModulo, matchTModulo]
      cases t with
      | idx m =>
        simp only [abtToPattern, Pattern.bvar.injEq, Term.idx.injEq]
        by_cases h : m = n
        · subst h
          simp only [ite_true, List.mem_singleton, forall_eq]
          exact ⟨⟨fun _ => none, rfl, List.nodup_nil, fun _ => rfl⟩,
                 ⟨[], rfl, List.nodup_nil, fun _ => rfl⟩⟩
        · simp [h]
      | node _ _ =>
        simp [abtToPattern]
    | .mvar v, t, _, _, _ => by
      simp only [treePatToPattern, Laws.matchModulo, matchTModulo, List.mem_singleton, forall_eq]
      have hmatch : BindingsMatchesSubst [(v, abtToPattern t)]
          (Function.update (fun _ => none) v (some t)) := by
        refine ⟨by simp, fun w => ?_⟩
        by_cases hw : v = w
        · subst hw; simp [Bindings.lookup]
        · simp [Bindings.lookup, beq_eq_false_iff_ne.mpr hw, Function.update, Ne.symm hw]
      exact ⟨⟨_, rfl, hmatch⟩, ⟨_, rfl, hmatch⟩⟩
    | .node h ps, t, hpat, ht, hst => by
      simp only [treePatToPattern, Laws.matchModulo, matchTModulo_node]
      constructor
      · intro bs hbs
        simp only [List.mem_append] at hbs
        rcases hbs with hdir | hwrap
        · cases t with
          | idx _ => simp [abtToPattern] at hdir
          | node h' fs =>
            simp only [abtToPattern] at hdir
            split at hdir
            · rename_i heq
              subst heq
              cases hst with
              | node _ hfs _ =>
                obtain ⟨τ, hτ, hbm⟩ := (matchAll_iff_matchFieldsTModulo laws ps fs hpat ht hfs).1 bs hdir
                exact ⟨τ, List.mem_append_left _ (by simp [hτ]), hbm⟩
            · cases hdir
        · simp only [List.mem_flatMap] at hwrap
          obtain ⟨pr, hpr, hmem⟩ := hwrap
          split at hmem
          · rename_i hcond
            obtain ⟨rfl, hcan⟩ := hcond
            cases ps with
            | nil => simp [treePatFieldsToPatternList, Laws.matchAll] at hmem
            | cons k subpat rest =>
              obtain ⟨rfl, hsub_zb, hrest_zb⟩ := hpat
              cases rest with
              | cons _ _ _ =>
                simp [treePatFieldsToPatternList, Laws.matchAll] at hmem
              | nil =>
                simp only [treePatFieldsToPatternList, Laws.matchAll, List.mem_flatMap,
                  List.mem_filterMap, List.mem_singleton] at hmem
                obtain ⟨one, hone, two, rfl, hmerge⟩ := hmem
                rw [mergeBindings_nil, Option.some.injEq] at hmerge
                subst hmerge
                have hcan' : cancelTerm (cancelSpecOfLaws laws) pr.2 (.cons 0 t .nil) =
                    .node pr.2 (.cons 0 t .nil) := by
                  have hlaw := laws_cancel_abtToPattern laws pr.2 (fs := .cons 0 t .nil) ⟨rfl, ht, trivial⟩
                  simp only [fieldsToPatternList] at hlaw
                  rw [hcan] at hlaw
                  exact abtToPattern_injective
                    (by
                      rcases cancelTerm_cases (cancelSpecOfLaws laws) pr.2 (.cons 0 t .nil) with
                        ⟨_, x, hsh, _, hres⟩ | hres
                      · rw [hres]; cases hsh; exact ht.2.1
                      · rw [hres]; exact ⟨rfl, ht, trivial⟩)
                    ⟨rfl, ht, trivial⟩ hlaw.symm
                have hst_wrap : SettledTerm (cancelSpecOfLaws laws) (.node pr.2 (.cons 0 t .nil)) :=
                  .node pr.2 (.cons 0 hst .nil) hcan'
                obtain ⟨τ, hτ, hbm⟩ :=
                  (matchModulo_iff_matchTModulo laws subpat (.node pr.2 (.cons 0 t .nil))
                    hsub_zb ⟨rfl, ht, trivial⟩ hst_wrap).1 one hone
                refine ⟨τ, List.mem_append_right _ ?_, hbm⟩
                simp only [List.mem_flatMap]
                exact ⟨pr, hpr, by simp [hcan', hτ]⟩
          · cases hmem
      · intro τ hτ
        simp only [List.mem_append] at hτ
        rcases hτ with hdir | hwrap
        · cases t with
          | idx _ => cases hdir
          | node h' fs =>
            dsimp only at hdir
            split at hdir
            · rename_i heq
              subst heq
              cases hst with
              | node _ hfs _ =>
                obtain ⟨bs, hbs, hbm⟩ :=
                  (matchAll_iff_matchFieldsTModulo laws ps fs hpat ht hfs).2 τ hdir
                exact ⟨bs, List.mem_append_left _ (by simp [abtToPattern, hbs]), hbm⟩
            · cases hdir
        · cases ps with
          | nil => cases hwrap
          | cons k subpat rest =>
            cases k with
            | succ _ => cases hwrap
            | zero =>
              cases rest with
              | cons _ _ _ => cases hwrap
              | nil =>
                obtain ⟨_, hsub_zb, _⟩ := hpat
                simp only [List.mem_flatMap] at hwrap
                obtain ⟨pr, hpr, hmem⟩ := hwrap
                split at hmem
                · rename_i hcond
                  obtain ⟨rfl, hcan'⟩ := hcond
                  have hst_wrap : SettledTerm (cancelSpecOfLaws laws) (.node pr.2 (.cons 0 t .nil)) :=
                    .node pr.2 (.cons 0 hst .nil) hcan'
                  obtain ⟨bs, hbs, hbm⟩ :=
                    (matchModulo_iff_matchTModulo laws subpat (.node pr.2 (.cons 0 t .nil))
                      hsub_zb ⟨rfl, ht, trivial⟩ hst_wrap).2 τ hmem
                  have hcan : laws.cancel pr.2 [abtToPattern t] = .apply pr.2 [abtToPattern t] := by
                    have hlaw := laws_cancel_abtToPattern laws pr.2 (fs := .cons 0 t .nil) ⟨rfl, ht, trivial⟩
                    simpa [fieldsToPatternList, abtToPattern, hcan'] using hlaw
                  refine ⟨bs, List.mem_append_right _ ?_, hbm⟩
                  simp only [List.mem_flatMap]
                  refine ⟨pr, hpr, ?_⟩
                  simp only [hcan, and_self, ite_true, treePatFieldsToPatternList, Laws.matchAll,
                    List.mem_flatMap, List.mem_filterMap, List.mem_singleton]
                  exact ⟨bs, hbs, [], rfl, mergeBindings_nil bs⟩
                · cases hmem

  theorem matchAll_iff_matchFieldsTModulo (laws : Laws) :
      ∀ (ps : TreePatFields String String) (fs : Fields String),
        TreePatFieldsZeroBinder ps → FieldsZeroBinder fs → SettledFields (cancelSpecOfLaws laws) fs →
        (∀ bs ∈ laws.matchAll (treePatFieldsToPatternList ps) (fieldsToPatternList fs),
          ∃ τ ∈ matchFieldsTModulo (cancelSpecOfLaws laws) ps (fun _ => none) fs,
            BindingsMatchesSubst bs τ) ∧
        (∀ τ ∈ matchFieldsTModulo (cancelSpecOfLaws laws) ps (fun _ => none) fs,
          ∃ bs ∈ laws.matchAll (treePatFieldsToPatternList ps) (fieldsToPatternList fs),
            BindingsMatchesSubst bs τ)
    | .nil, .nil, _, _, _ => by
      simp only [treePatFieldsToPatternList, fieldsToPatternList, Laws.matchAll,
        matchFieldsTModulo, List.mem_singleton, forall_eq]
      exact ⟨⟨fun _ => none, rfl, List.nodup_nil, fun _ => rfl⟩,
             ⟨[], rfl, List.nodup_nil, fun _ => rfl⟩⟩
    | .nil, .cons _ _ _, _, _, _ => by
      simp [treePatFieldsToPatternList, fieldsToPatternList, Laws.matchAll, matchFieldsTModulo]
    | .cons _ _ _, .nil, _, _, _ => by
      simp [treePatFieldsToPatternList, fieldsToPatternList, Laws.matchAll, matchFieldsTModulo]
    | .cons k pat rest, .cons k' t ts, hzb_ps, hzb_fs, hsf => by
      obtain ⟨rfl, hpat, hrest⟩ := hzb_ps
      obtain ⟨rfl, ht, hts⟩ := hzb_fs
      cases hsf with
      | cons _ hst hsts =>
        simp only [treePatFieldsToPatternList, fieldsToPatternList, Laws.matchAll,
          matchFieldsTModulo, ite_true]
        constructor
        · intro bs hbs
          obtain ⟨one, hone, two, htwo, hmerge⟩ := mem_matchAll.mp hbs
          obtain ⟨σ₁, hσ₁, hnd1, hlook1⟩ :=
            (matchModulo_iff_matchTModulo laws pat t hpat ht hst).1 one hone
          obtain ⟨σ₂, hσ₂, hnd2, hlook2⟩ :=
            (matchAll_iff_matchFieldsTModulo laws rest ts hrest hts hsts).1 two htwo
          obtain ⟨hnd3, hagree, hlook3⟩ := (mergeBindings_spec two one hnd1 hnd2).1 bs hmerge
          have hzb1 := matchTModulo_zeroBinder pat (fun _ => none) t (fun _ _ h => nomatch h) ht σ₁ hσ₁
          have hzb2 := matchFieldsTModulo_zeroBinder rest (fun _ => none) ts (fun _ _ h => nomatch h) hts σ₂ hσ₂
          have hst1 := matchTModulo_settled pat (fun _ => none) t (fun _ _ h => nomatch h) hst σ₁ hσ₁
          let τ : Subst String (Term String) := fun v => (σ₁ v).or (σ₂ v)
          have hcompat : ∀ v a b, σ₁ v = some a → σ₂ v = some b → a = b := by
            intro v a b ha hb
            have h1 : one.lookup v = some (abtToPattern a) := by rw [hlook1 v, ha]; rfl
            have h2 : two.lookup v = some (abtToPattern b) := by rw [hlook2 v, hb]; rfl
            exact abtToPattern_injective (hzb1 v a ha) (hzb2 v b hb) (hagree v _ _ h1 h2)
          have hτ2 : τ ∈ matchFieldsTModulo (cancelSpecOfLaws laws) rest σ₁ ts :=
            (matchFieldsTModulo_split hst1 hsts).mpr ⟨σ₂, hσ₂, hcompat, fun _ => rfl⟩
          refine ⟨τ, List.mem_flatMap.mpr ⟨σ₁, hσ₁, hτ2⟩, hnd3, fun v => ?_⟩
          rw [hlook3 v, hlook1 v, hlook2 v]
          simp only [τ]
          cases σ₁ v <;> cases σ₂ v <;> rfl
        · intro τ hτ
          obtain ⟨σ₁, hσ₁, hτ2⟩ := List.mem_flatMap.mp hτ
          have hst1 := matchTModulo_settled pat (fun _ => none) t (fun _ _ h => nomatch h) hst σ₁ hσ₁
          obtain ⟨σ₂, hσ₂, hcompat, hor⟩ := (matchFieldsTModulo_split hst1 hsts).mp hτ2
          obtain ⟨one, hone, hnd1, hlook1⟩ :=
            (matchModulo_iff_matchTModulo laws pat t hpat ht hst).2 σ₁ hσ₁
          obtain ⟨two, htwo, hnd2, hlook2⟩ :=
            (matchAll_iff_matchFieldsTModulo laws rest ts hrest hts hsts).2 σ₂ hσ₂
          have hcompatP : ∀ v p1 p2, one.lookup v = some p1 → two.lookup v = some p2 → p1 = p2 := by
            intro v p1 p2 h1 h2
            rw [hlook1 v, Option.map_eq_some_iff] at h1
            rw [hlook2 v, Option.map_eq_some_iff] at h2
            obtain ⟨a, ha, rfl⟩ := h1
            obtain ⟨b, hb, rfl⟩ := h2
            exact congrArg abtToPattern (hcompat v a b ha hb)
          obtain ⟨bs, hmerge⟩ := (mergeBindings_spec two one hnd1 hnd2).2 hcompatP
          obtain ⟨hnd3, _, hlook3⟩ := (mergeBindings_spec two one hnd1 hnd2).1 bs hmerge
          refine ⟨bs, mem_matchAll.mpr ⟨one, hone, two, htwo, hmerge⟩, hnd3, fun v => ?_⟩
          rw [hlook3 v, hlook1 v, hlook2 v, hor v]
          cases σ₁ v <;> cases σ₂ v <;> rfl

end

/-- **Place-level bridge to `ConstructorLaws.Laws.matchModulo` (forward)**:
every `ConstructorLaws` match on the canonical 0-binder fragment is matched
zero-materialization by `matchPlaceModulo` on any `Backing`. -/
theorem matchModulo_to_matchPlaceModulo (laws : Laws)
    (V : Backing (termBindingSyntax String) B Node) (b : B) {d : Nat}
    {pat : TreePat String String} {p : Place Node String}
    (hpat : TreePatZeroBinder pat) (hp : p.WF d)
    (hzb : TermZeroBinder (denoteAt V b d p))
    {bs : Bindings}
    (hbs : bs ∈ laws.matchModulo (treePatToPattern pat)
      (laws.canonical (abtToPattern (denoteAt V b d p)))) :
    ∃ τ ∈ matchPlaceModulo V b (cancelSpecOfLaws laws) d pat (fun _ => none) p,
      BindingsMatchesSubst bs (denoteCanonSubst V b (cancelSpecOfLaws laws) τ) := by
  rw [laws_canonical_abtToPattern laws hzb] at hbs
  obtain ⟨τT, hτT, hbm⟩ :=
    (matchModulo_iff_matchTModulo laws pat (canonTerm (cancelSpecOfLaws laws) (denoteAt V b d p))
      hpat (canonTerm_zeroBinder _ hzb) (settled_canonTerm _ _)).1 bs hbs
  have hcomm := matchPlaceModulo_commutes V b (cancelSpecOfLaws laws) d pat (fun _ => none) p
    (fun _ _ _ h => nomatch h) hp
  have hempty : denoteCanonSubst V b (cancelSpecOfLaws laws) (fun _ : String => none) =
      fun _ => none := rfl
  rw [hempty] at hcomm
  rw [← hcomm] at hτT
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτT
  exact ⟨τ, hτ, hbm⟩

/-- **Place-level bridge to `ConstructorLaws.Laws.matchModulo` (backward)**:
every `matchPlaceModulo` answer on the 0-binder fragment corresponds to a
`ConstructorLaws.Laws.matchModulo` binding list. -/
theorem matchPlaceModulo_to_matchModulo (laws : Laws)
    (V : Backing (termBindingSyntax String) B Node) (b : B) {d : Nat}
    {pat : TreePat String String} {p : Place Node String}
    (hpat : TreePatZeroBinder pat) (hp : p.WF d)
    (hzb : TermZeroBinder (denoteAt V b d p))
    {τ : Subst String (Nat × Place Node String)}
    (hτ : τ ∈ matchPlaceModulo V b (cancelSpecOfLaws laws) d pat (fun _ => none) p) :
    ∃ bs ∈ laws.matchModulo (treePatToPattern pat)
      (laws.canonical (abtToPattern (denoteAt V b d p))),
      BindingsMatchesSubst bs (denoteCanonSubst V b (cancelSpecOfLaws laws) τ) := by
  rw [laws_canonical_abtToPattern laws hzb]
  have hcomm := matchPlaceModulo_commutes V b (cancelSpecOfLaws laws) d pat (fun _ => none) p
    (fun _ _ _ h => nomatch h) hp
  have hempty : denoteCanonSubst V b (cancelSpecOfLaws laws) (fun _ : String => none) =
      fun _ => none := rfl
  rw [hempty] at hcomm
  have hτT : denoteCanonSubst V b (cancelSpecOfLaws laws) τ ∈
      matchTModulo (cancelSpecOfLaws laws) pat (fun _ => none)
        (canonTerm (cancelSpecOfLaws laws) (denoteAt V b d p)) := by
    rw [← hcomm]
    exact List.mem_map_of_mem hτ
  exact (matchModulo_iff_matchTModulo laws pat (canonTerm (cancelSpecOfLaws laws) (denoteAt V b d p))
    hpat (canonTerm_zeroBinder _ hzb) (settled_canonTerm _ _)).2 _ hτT

end ConstructorLawsBridge

end CancelModulo

/-! ## 5. Concrete positive and negative controls -/

namespace Controls

/-- Small operator head alphabet supporting pairs, application, lambda binders,
quote/drop (`@`/`*`), unary `f`, and constants `a` / `c7`. -/
inductive CtrlHead where
  | pair
  | app
  | lam
  | quote
  | drop
  | f
  | a
  | c7
  deriving DecidableEq, Repr

abbrev CtrlTerm := Term CtrlHead
abbrev CtrlPlace := Place CtrlTerm CtrlHead
abbrev ctrlBack : Backing (termBindingSyntax CtrlHead) Unit CtrlTerm := termBacking CtrlHead
abbrev emptyPlaceSubst : Subst Nat (Nat × CtrlPlace) := fun _ => none

def tConst (h : CtrlHead) : CtrlTerm := .node h .nil
def tUnary (h : CtrlHead) (x : CtrlTerm) : CtrlTerm := .node h (.cons 0 x .nil)
def tPair (x y : CtrlTerm) : CtrlTerm := .node .pair (.cons 0 x (.cons 0 y .nil))
def tApp (x y : CtrlTerm) : CtrlTerm := .node .app (.cons 0 x (.cons 0 y .nil))
def tLam (body : CtrlTerm) : CtrlTerm := .node .lam (.cons 1 body .nil)

/-- Two-sided `@`/`*` cancellation specification: `@(* x) = x` and `*(@ x) = x`. -/
def quoteDropSpec : CancelSpec CtrlHead :=
  ⟨[(.quote, .drop), (.drop, .quote)]⟩

theorem quoteDropSpec_apart : quoteDropSpec.Apart := by
  intro p₁ hp₁ p₂ hp₂ hlink
  simp only [quoteDropSpec, List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
  rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;> simp_all

theorem quoteDropSpec_nodup : quoteDropSpec.pairs.Nodup := by
  decide

/-! ### Positive Control 1: non-linear `(pair $0 $0)` across distinct `Place` representations -/

/-- `(pair $0 $0)`. -/
def patPairDiag : TreePat CtrlHead Nat :=
  .node .pair (.cons 0 (.mvar 0) (.cons 0 (.mvar 0) .nil))

/-- Place 1: closure `(f (idx 0))` with active env `[.app .a []]` at origin 0. -/
def placeFA_clos : CtrlPlace :=
  .clos (tUnary .f (.idx 0)) [.app .a []] 0

/-- Place 2: synthetic `.app .f [.clos (tConst .a) [] 0]` — structurally distinct
from `placeFA_clos` yet denoting the exact same term `(f a)`. -/
def placeFA_app : CtrlPlace :=
  .app .f [.clos (tConst .a) [] 0]

def placePairSame : CtrlPlace :=
  .app .pair [placeFA_clos, placeFA_app]

theorem placeFA_clos_wf : placeFA_clos.WF 0 := by
  rw [placeFA_clos, Place.wf_clos]
  refine ⟨Nat.le_refl 0, fun q hq => ?_⟩
  simp only [List.mem_singleton] at hq
  subst hq
  rw [Place.wf_app]
  intro _ hm; cases hm

theorem placeFA_app_wf : placeFA_app.WF 0 := by
  rw [placeFA_app, Place.wf_app]
  intro q hq
  simp only [List.mem_singleton] at hq
  subst hq
  rw [Place.wf_clos]
  exact ⟨Nat.le_refl 0, fun _ hm => nomatch hm⟩

theorem placePairSame_wf : placePairSame.WF 0 := by
  rw [placePairSame, Place.wf_app]
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact placeFA_clos_wf
  · exact placeFA_app_wf

/-- **Positive 1:** `(pair $0 $0)` matches `(pair placeFA_clos placeFA_app)` even
though `placeFA_clos ≠ placeFA_app`, succeeding via zero-materialization
`eqPlaceAt` and binding `$0` to `(0, placeFA_clos)` without materializing `(f a)`. -/
theorem positive1_nonlinear_distinct_places :
    placeFA_clos ≠ placeFA_app ∧
    denoteAt ctrlBack () 0 placeFA_clos = denoteAt ctrlBack () 0 placeFA_app ∧
    ((matchPlace ctrlBack () 0 patPairDiag emptyPlaceSubst placePairSame).map fun σ => σ 0) =
      some (some (0, placeFA_clos)) := by
  have hne : placeFA_clos ≠ placeFA_app := fun h => by cases h
  have hden : denoteAt ctrlBack () 0 placeFA_clos = denoteAt ctrlBack () 0 placeFA_app := by
    simp [placeFA_clos, placeFA_app, denoteAt_clos, denoteAt_app, ctrlBack, termBacking,
      Backing.identity, termBindingSyntax, tUnary, tConst, termSubst, fieldsSubst, listToFields, upN]
  have hmatch :
      ((matchPlace ctrlBack () 0 patPairDiag emptyPlaceSubst placePairSame).map fun σ => σ 0) =
        some (some (0, placeFA_clos)) := by
    have heq : eqPlaceAt ctrlBack () 0 placeFA_clos 0 placeFA_app = true :=
      (eqPlaceAt_iff ctrlBack () placeFA_clos_wf (place_wellShaped_term _)
        placeFA_app_wf (place_wellShaped_term _)).mpr hden
    simp [patPairDiag, placePairSame, matchPlace, matchPlaceFields, openLayer, heq]
  exact ⟨hne, hden, hmatch⟩

/-- **Positive 1b (`Sources.Matcher`):** `placeMatcher` finds the unique valid
`WFPlace` substitution for `(pair $0 $0)` on `placePairSame`. -/
theorem positive1_placeMatcher_succeeds :
    (placeMatcher ctrlBack () patPairDiag (fun _ => none)
      ⟨0, placePairSame, placePairSame_wf, place_wellShaped_term _⟩).length = 1 := by
  obtain ⟨_, _, hm⟩ := positive1_nonlinear_distinct_places
  unfold placeMatcher matchWFPlace
  split
  · rename_i hnone
    change matchPlace ctrlBack () 0 patPairDiag emptyPlaceSubst placePairSame = none at hnone
    rw [hnone] at hm; cases hm
  · rfl

/-! ### Positive Control 2: under-binder matching at `d > 0` without shifting `env`, plus `noFreeBelow` & `matchPlaceScoped` -/

/-- `(lam (app (idx 0) $0))`. -/
def patLamApplyBound : TreePat CtrlHead Nat :=
  .node .lam (.cons 1 (.node .app (.cons 0 (.idx 0) (.cons 0 (.mvar 0) .nil))) .nil)

/-- Closure `λ. (app (idx 0) (idx 1))` with active env `[.rigid 0]` formed at
origin `1`, evaluated at ambient depth `2` (so env entry `.rigid 0` denotes
outer variable `idx 1` at depth `2`, and `idx 2` under the `lam` binder at
depth `3`, with zero shifting of `env`!). -/
def placeLamClos : CtrlPlace :=
  .clos (tLam (tApp (.idx 0) (.idx 1))) [.rigid 0] 1

theorem placeLamClos_wf : placeLamClos.WF 2 := by
  rw [placeLamClos, Place.wf_clos]
  refine ⟨by omega, fun q hq => ?_⟩
  simp only [List.mem_singleton] at hq
  subst hq
  rw [Place.wf_rigid]; omega

/-- **Positive 2:** `(lam (app (idx 0) $0))` matches `placeLamClos` at depth `2`
without shifting `env`: bound variable `0` matches `.idx 0`, `$0` binds a valid
closure place at depth `3` denoting `.idx 2` (so `noFreeBelow ... 3 1 = true`),
and `matchPlaceScoped` accepts it! -/
theorem positive2_under_binder_scoped :
    ∃ τ, matchPlaceScoped ctrlBack () 2 0 patLamApplyBound emptyPlaceSubst placeLamClos = some τ ∧
      (∀ v rel p, τ v = some (rel, p) → p.WF (2 + rel) ∧ noFreeBelow ctrlBack () (2 + rel) rel p = true) ∧
      denoteScopedSubst ctrlBack () 2 τ 0 = some (.idx 1) := by
  have hden : denoteAt ctrlBack () 2 placeLamClos = tLam (tApp (.idx 0) (.idx 2)) := by
    simp [placeLamClos, denoteAt_clos, denoteAt_rigid, ctrlBack, termBacking, Backing.identity,
      termBindingSyntax, tLam, tApp, termSubst, fieldsSubst, Term.lift, upN]
  let τT : Subst Nat CtrlTerm := Function.update (fun _ => none) 0 (some (.idx 1))
  have hinst : instScoped 0 τT patLamApplyBound = some (denoteAt ctrlBack () 2 placeLamClos) := by
    rw [hden]
    simp [patLamApplyBound, instScoped, instFieldsScoped, τT, Term.lift, tLam, tApp]
  obtain ⟨τ, hmatch, hdenτ⟩ :=
    matchPlaceScoped_complete ctrlBack () 2 0 patLamApplyBound emptyPlaceSubst τT placeLamClos
      (fun _ _ _ h => nomatch h) placeLamClos_wf
      (fun _ _ h => nomatch h)
      (fun v hnot => by
        have hne : v ≠ 0 := by simpa [patLamApplyBound, TreePat.vars, TreePatFields.vars] using hnot
        simp [τT, hne, denoteScopedSubst])
      hinst
  have hwf := (matchPlaceScoped_sound ctrlBack () 2 0 patLamApplyBound emptyPlaceSubst τ
    placeLamClos (fun _ _ _ h => nomatch h) placeLamClos_wf hmatch).1
  exact ⟨τ, hmatch, hwf, by rw [hdenτ]; simp [τT]⟩

/-- **Positive 2b (cross-depth repeated metavariable):** `(pair $0 (lam (app (idx 0) $0)))`
matches `(pair (rigid 0) placeLamClos)` at depth `2` via `matchPlaceScoped`,
reconciling `$0` at depth `2` (`idx 1`) and under `lam` at depth `3` (`idx 2`)
by O(0) `Place` weakening! -/
def patCrossDepth : TreePat CtrlHead Nat :=
  .node .pair (.cons 0 (.mvar 0) (.cons 0 patLamApplyBound .nil))

theorem positive2b_cross_depth_weakening :
    ∃ τ, matchPlaceScoped ctrlBack () 2 0 patCrossDepth emptyPlaceSubst
        (.app .pair [.rigid 0, placeLamClos]) = some τ ∧
      denoteScopedSubst ctrlBack () 2 τ 0 = some (.idx 1) := by
  have hpwf : (Place.app .pair [.rigid 0, placeLamClos]).WF 2 := by
    rw [Place.wf_app]
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [Place.wf_rigid]; omega
    · exact placeLamClos_wf
  have hden : denoteAt ctrlBack () 2 (.app .pair [.rigid 0, placeLamClos]) =
      tPair (.idx 1) (tLam (tApp (.idx 0) (.idx 2))) := by
    simp [placeLamClos, denoteAt_app, denoteAt_clos, denoteAt_rigid, ctrlBack, termBacking,
      Backing.identity, termBindingSyntax, listToFields, tPair, tLam, tApp,
      termSubst, fieldsSubst, Term.lift, upN]
  let τT : Subst Nat CtrlTerm := Function.update (fun _ => none) 0 (some (.idx 1))
  have hinst : instScoped 0 τT patCrossDepth =
      some (denoteAt ctrlBack () 2 (.app .pair [.rigid 0, placeLamClos])) := by
    rw [hden]
    simp [patCrossDepth, patLamApplyBound, instScoped, instFieldsScoped,
      τT, Term.lift, tPair, tLam, tApp]
  obtain ⟨τ, hmatch, hdenτ⟩ :=
    matchPlaceScoped_complete ctrlBack () 2 0 patCrossDepth emptyPlaceSubst τT
      (.app .pair [.rigid 0, placeLamClos])
      (fun _ _ _ h => nomatch h) hpwf
      (fun _ _ h => nomatch h)
      (fun v hnot => by
        have hne : v ≠ 0 := by
          simpa [patCrossDepth, patLamApplyBound, TreePat.vars, TreePatFields.vars] using hnot
        simp [τT, hne, denoteScopedSubst])
      hinst
  exact ⟨τ, hmatch, by rw [hdenτ]; simp [τT]⟩

/-! ### Positive Control 3: `@`/`*` cancellation modulo matching with O(1) lazy wrapping -/

/-- `(@ $0)`. -/
def patQuoteVar : TreePat CtrlHead Nat :=
  .node .quote (.cons 0 (.mvar 0) .nil)

/-- `(f $0)`. -/
def patFVar : TreePat CtrlHead Nat :=
  .node .f (.cons 0 (.mvar 0) .nil)

/-- Plain place `c7`. -/
def placeC7 : CtrlPlace := .clos (tConst .c7) [] 0

/-- Nested canceling place `@(@(*(*(f a))))`. -/
def placeNestedCancelFA : CtrlPlace :=
  .clos (tUnary .quote (tUnary .quote (tUnary .drop (tUnary .drop (tUnary .f (tConst .a)))))) [] 0

/-- **Positive 3a (O(1) lazy wrapping):** `(@ $0)` matches plain `placeC7` by
lazily wrapping `.app .drop [placeC7]` without copying or materializing `placeC7`! -/
theorem positive3a_quote_wraps_plain_O1 :
    (matchPlaceModulo ctrlBack () quoteDropSpec 0 patQuoteVar emptyPlaceSubst placeC7).map
        (fun σ => σ 0) =
      [some (0, .app .drop [placeC7])] := by
  have hlayer : openLayer ctrlBack () 0 placeC7 = .op .c7 [] := by
    rw [openLayer.eq_def]; rfl
  have hopen : openCanonicalLayer ctrlBack () quoteDropSpec 0 placeC7 = .op .c7 [] := by
    unfold openCanonicalLayer
    rw [openCanonicalLayerP]
    split
    · rename_i _ h₁; rw [hlayer] at h₁; cases h₁
    · rename_i _ _ h₁; rw [hlayer] at h₁; cases h₁
    · rename_i _ _ _ h₁; rw [hlayer] at h₁; cases h₁; rfl
  rw [patQuoteVar, matchPlaceModulo_node]
  rw [hopen]
  simp [quoteDropSpec, canWrapLayer, matchPlaceModulo]

/-- **Positive 3b (lazy nested cancellation):** `(f $0)` matches `@(@(*(*(f a))))`
via `openCanonicalLayer`, binding `$0` with denotation `a` without rewriting
subtrees! -/
theorem positive3b_nested_cancel_peeled :
    ∃ τ ∈ matchPlaceModulo ctrlBack () quoteDropSpec 0 patFVar emptyPlaceSubst placeNestedCancelFA,
      denoteCanonSubst ctrlBack () quoteDropSpec τ 0 = some (tConst .a) := by
  have hwf : placeNestedCancelFA.WF 0 := by
    rw [placeNestedCancelFA, Place.wf_clos]
    exact ⟨Nat.le_refl 0, fun _ hm => nomatch hm⟩
  have hden : denoteAt ctrlBack () 0 placeNestedCancelFA =
      tUnary .quote (tUnary .quote (tUnary .drop (tUnary .drop (tUnary .f (tConst .a))))) := by
    simp [placeNestedCancelFA, denoteAt_clos, ctrlBack, termBacking, Backing.identity,
      termBindingSyntax, tUnary, tConst, termSubst, fieldsSubst]
  have hcan : canonTerm quoteDropSpec (denoteAt ctrlBack () 0 placeNestedCancelFA) =
      tUnary .f (tConst .a) := by
    rw [hden]
    simp [tUnary, tConst, canonTerm, canonFields, cancelTerm, quoteDropSpec]
  have hcomm := matchPlaceModulo_commutes ctrlBack () quoteDropSpec 0 patFVar emptyPlaceSubst
    placeNestedCancelFA (fun _ _ _ h => nomatch h) hwf
  rw [hcan] at hcomm
  have hmemT : Function.update (fun _ => none) 0 (some (tConst .a)) ∈
      matchTModulo quoteDropSpec patFVar (fun _ => none) (tUnary .f (tConst .a)) := by
    simp [patFVar, tUnary, tConst, matchTModulo, matchFieldsTModulo, quoteDropSpec]
  have hempty : denoteCanonSubst ctrlBack () quoteDropSpec emptyPlaceSubst = fun _ => none := rfl
  rw [hempty] at hcomm
  rw [← hcomm] at hmemT
  obtain ⟨τ, hτ, hτeq⟩ := List.mem_map.mp hmemT
  exact ⟨τ, hτ, by rw [hτeq]; simp⟩

/-! ### Negative Control 1: non-linear `(pair $0 $0)` rejects distinct denotations -/

def placePairDiff : CtrlPlace :=
  .app .pair [.clos (tConst .a) [] 0, .clos (tConst .c7) [] 0]

theorem negative1_nonlinear_distinct_rejected :
    matchPlace ctrlBack () 0 patPairDiag emptyPlaceSubst placePairDiff = none := by
  have ha_wf : (Place.clos (tConst .a) [] 0 : CtrlPlace).WF 0 := by
    rw [Place.wf_clos]; exact ⟨Nat.le_refl 0, fun _ hm => nomatch hm⟩
  have hc7_wf : (Place.clos (tConst .c7) [] 0 : CtrlPlace).WF 0 := by
    rw [Place.wf_clos]; exact ⟨Nat.le_refl 0, fun _ hm => nomatch hm⟩
  have hne : denoteAt ctrlBack () 0 (.clos (tConst .a) [] 0) ≠
      denoteAt ctrlBack () 0 (.clos (tConst .c7) [] 0) := by
    simp [denoteAt_clos, ctrlBack, termBacking, Backing.identity, termBindingSyntax,
      tConst, termSubst, fieldsSubst]
  have hfalse : eqPlaceAt ctrlBack () 0 (.clos (tConst .a) [] 0) 0 (.clos (tConst .c7) [] 0) = false := by
    cases hb : eqPlaceAt ctrlBack () 0 (.clos (tConst .a) [] 0) 0 (.clos (tConst .c7) [] 0) with
    | false => rfl
    | true =>
      exact absurd ((eqPlaceAt_iff ctrlBack () ha_wf (place_wellShaped_term _)
        hc7_wf (place_wellShaped_term _)).mp hb) hne
  simp [patPairDiag, placePairDiff, matchPlace, matchPlaceFields, openLayer, hfalse]

/-! ### Negative Control 2: `matchPlaceScoped` rejects capture of inner bound variable -/

/-- `λ. (app (idx 0) (idx 0))`: the second argument IS the inner bound variable `idx 0`,
so binding `$0` in `(lam (app (idx 0) $0))` would capture it! -/
def placeLamCapturing : CtrlPlace :=
  .clos (tLam (tApp (.idx 0) (.idx 0))) [] 0

theorem negative2_capture_rejected :
    noFreeBelow ctrlBack () 1 1 (.rigid 0) = false ∧
    matchPlaceScoped ctrlBack () 0 0 patLamApplyBound emptyPlaceSubst placeLamCapturing = none := by
  have hwf_rig : (Place.rigid (Node := CtrlTerm) (H := CtrlHead) 0).WF 1 := by
    rw [Place.wf_rigid]; omega
  have hnf_false : noFreeBelow ctrlBack () 1 1 (.rigid 0) = false := by
    cases hb : noFreeBelow ctrlBack () 1 1 (.rigid 0) with
    | false => rfl
    | true =>
      have hspec := (noFreeBelow_iff ctrlBack () hwf_rig).mp hb 0 (by omega)
      rw [denoteAt_rigid] at hspec
      simp [termBindingSyntax] at hspec
  have hwf_lam : placeLamCapturing.WF 0 := by
    rw [placeLamCapturing, Place.wf_clos]; exact ⟨Nat.le_refl 0, fun _ hm => nomatch hm⟩
  have hden_lam : denoteAt ctrlBack () 0 placeLamCapturing = tLam (tApp (.idx 0) (.idx 0)) := by
    simp [placeLamCapturing, denoteAt_clos, ctrlBack, termBacking, Backing.identity,
      termBindingSyntax, tLam, tApp, termSubst, fieldsSubst, upN]
  have hnone : matchPlaceScoped ctrlBack () 0 0 patLamApplyBound emptyPlaceSubst placeLamCapturing = none := by
    cases hres : matchPlaceScoped ctrlBack () 0 0 patLamApplyBound emptyPlaceSubst placeLamCapturing with
    | none => rfl
    | some τ =>
      have hinst := (matchPlaceScoped_sound ctrlBack () 0 0 patLamApplyBound emptyPlaceSubst τ
        placeLamCapturing (fun _ _ _ h => nomatch h) hwf_lam hres).2.2.2
      rw [hden_lam] at hinst
      simp only [patLamApplyBound, instScoped, instFieldsScoped, tLam, tApp] at hinst
      cases hv : denoteScopedSubst ctrlBack () 0 τ 0 with
      | none => simp [hv] at hinst
      | some t₀ =>
        simp only [hv, Option.map_some, Option.some.injEq, Term.node.injEq, Fields.cons.injEq,
          true_and, and_true] at hinst
        have hnf0 := freeAt_lift_zero_false 1 t₀ 0 (by omega)
        rw [hinst] at hnf0
        simp at hnf0
  exact ⟨hnf_false, hnone⟩

/-- **Scope window check control:** `noFreeBelow` accepts `λ. (idx 0)` at `cutoff = 1`
(index `0` is locally bound by `lam`) and rejects `λ. (idx 1)` at `cutoff = 1`
(index `1` refers to the outer bound variable `0`). -/
theorem negative2b_noFreeBelow_local_vs_outer :
    noFreeBelow ctrlBack () 1 1 (.clos (tLam (.idx 0)) [] 1) = true ∧
    noFreeBelow ctrlBack () 1 1 (.clos (tLam (.idx 1)) [] 1) = false := by
  have hwf0 : (Place.clos (tLam (.idx 0)) [] 1 : CtrlPlace).WF 1 := by
    rw [Place.wf_clos]; exact ⟨Nat.le_refl 1, fun _ hm => nomatch hm⟩
  have hwf1 : (Place.clos (tLam (.idx 1)) [] 1 : CtrlPlace).WF 1 := by
    rw [Place.wf_clos]; exact ⟨Nat.le_refl 1, fun _ hm => nomatch hm⟩
  constructor
  · refine (noFreeBelow_iff ctrlBack () hwf0).mpr ?_
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [denoteAt_clos, ctrlBack, termBacking, Backing.identity, termBindingSyntax,
      tLam, termSubst, fieldsSubst, upN, Thinnings.freeAt, Thinnings.fieldsFreeAt]
  · cases hb : noFreeBelow ctrlBack () 1 1 (.clos (tLam (.idx 1)) [] 1) with
    | false => rfl
    | true =>
      have hspec := (noFreeBelow_iff ctrlBack () hwf1).mp hb 0 (by omega)
      simp [denoteAt_clos, ctrlBack, termBacking, Backing.identity, termBindingSyntax,
        tLam, termSubst, fieldsSubst, upN, Term.lift, Thinnings.fieldsFreeAt] at hspec

/-! ### Negative Control 3: binder-count mismatch rejected AND `@($0)` finite 1-solution on `*p` and `@p` -/

/-- Pattern with `lam` head expecting `0` binders instead of `1`. -/
def patLamWrongBinderCount : TreePat CtrlHead Nat :=
  .node .lam (.cons 0 (.mvar 0) .nil)

/-- **Negative 3a:** binder-count mismatch (`0` vs `1`) is rejected even though
the head `.lam` matches. -/
theorem negative3a_binder_arity_mismatch :
    matchPlace ctrlBack () 0 patLamWrongBinderCount emptyPlaceSubst
      (.clos (tLam (.idx 0)) [] 0) = none := by
  simp [patLamWrongBinderCount, matchPlace, matchPlaceFields, openLayer, ctrlBack, termBacking,
    Backing.identity, termBindingSyntax, termSplit, tLam, fieldsToList]

/-- **Negative 3b (termination and exact 1-solution uniqueness):**
matching `(@ $0)` against `(* c7)` under two-sided `[(@, *), (*, @)]` terminates
with exactly 1 solution (`$0 ↦ .app .drop [(* c7)]`), and matching `(@ $0)`
against `(@ c7)` terminates with exactly 1 solution (`$0 ↦ c7`) — no infinite
wrapping loop and no duplicate solutions! -/
theorem negative3b_quote_finite_unique :
    let placeDropC7 : CtrlPlace := .clos (tUnary .drop (tConst .c7)) [] 0
    let placeQuoteC7 : CtrlPlace := .clos (tUnary .quote (tConst .c7)) [] 0
    (matchPlaceModulo ctrlBack () quoteDropSpec 0 patQuoteVar emptyPlaceSubst placeDropC7).length = 1 ∧
    (matchPlaceModulo ctrlBack () quoteDropSpec 0 patQuoteVar emptyPlaceSubst placeDropC7).map
        (fun σ => (denoteCanonSubst ctrlBack () quoteDropSpec σ) 0) =
      [some (tUnary .drop (tUnary .drop (tConst .c7)))] ∧
    (matchPlaceModulo ctrlBack () quoteDropSpec 0 patQuoteVar emptyPlaceSubst placeQuoteC7).length = 1 ∧
    (matchPlaceModulo ctrlBack () quoteDropSpec 0 patQuoteVar emptyPlaceSubst placeQuoteC7).map
        (fun σ => (denoteCanonSubst ctrlBack () quoteDropSpec σ) 0) =
      [some (tConst .c7)] := by
  intro placeDropC7 placeQuoteC7
  have hwfD : placeDropC7.WF 0 := by
    rw [Place.wf_clos]; exact ⟨Nat.le_refl 0, fun _ hm => nomatch hm⟩
  have hwfQ : placeQuoteC7.WF 0 := by
    rw [Place.wf_clos]; exact ⟨Nat.le_refl 0, fun _ hm => nomatch hm⟩
  have hdenD : denoteAt ctrlBack () 0 placeDropC7 = tUnary .drop (tConst .c7) := by
    simp [placeDropC7, denoteAt_clos, ctrlBack, termBacking, Backing.identity,
      termBindingSyntax, tUnary, tConst, termSubst, fieldsSubst]
  have hdenQ : denoteAt ctrlBack () 0 placeQuoteC7 = tUnary .quote (tConst .c7) := by
    simp [placeQuoteC7, denoteAt_clos, ctrlBack, termBacking, Backing.identity,
      termBindingSyntax, tUnary, tConst, termSubst, fieldsSubst]
  have hcommD := matchPlaceModulo_commutes ctrlBack () quoteDropSpec 0 patQuoteVar emptyPlaceSubst
    placeDropC7 (fun _ _ _ h => nomatch h) hwfD
  have hcommQ := matchPlaceModulo_commutes ctrlBack () quoteDropSpec 0 patQuoteVar emptyPlaceSubst
    placeQuoteC7 (fun _ _ _ h => nomatch h) hwfQ
  have hcanD : canonTerm quoteDropSpec (denoteAt ctrlBack () 0 placeDropC7) =
      tUnary .drop (tConst .c7) := by
    rw [hdenD]; simp [tUnary, tConst, canonTerm, canonFields, cancelTerm, quoteDropSpec]
  have hcanQ : canonTerm quoteDropSpec (denoteAt ctrlBack () 0 placeQuoteC7) =
      tUnary .quote (tConst .c7) := by
    rw [hdenQ]; simp [tUnary, tConst, canonTerm, canonFields, cancelTerm, quoteDropSpec]
  have hempty : denoteCanonSubst ctrlBack () quoteDropSpec emptyPlaceSubst = fun _ => none := rfl
  rw [hcanD, hempty] at hcommD
  rw [hcanQ, hempty] at hcommQ
  have hlistD : matchTModulo quoteDropSpec patQuoteVar (fun _ => none) (tUnary .drop (tConst .c7)) =
      [Function.update (fun _ => none) 0 (some (tUnary .drop (tUnary .drop (tConst .c7))))] := by
    simp [patQuoteVar, tUnary, tConst, matchTModulo, cancelTerm, quoteDropSpec]
  have hlistQ : matchTModulo quoteDropSpec patQuoteVar (fun _ => none) (tUnary .quote (tConst .c7)) =
      [Function.update (fun _ => none) 0 (some (tConst .c7))] := by
    simp [patQuoteVar, tUnary, tConst, matchTModulo, matchFieldsTModulo, cancelTerm, quoteDropSpec]
  rw [hlistD] at hcommD
  rw [hlistQ] at hcommQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := congrArg List.length hcommD
    simpa using this
  · have := congrArg (List.map fun σ : Subst Nat CtrlTerm => σ 0) hcommD
    simpa [List.map_map, Function.comp_def] using this
  · have := congrArg List.length hcommQ
    simpa using this
  · have := congrArg (List.map fun σ : Subst Nat CtrlTerm => σ 0) hcommQ
    simpa [List.map_map, Function.comp_def] using this

end Controls

end Mettapedia.Machines.Places
