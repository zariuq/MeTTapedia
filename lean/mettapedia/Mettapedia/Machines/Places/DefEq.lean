module

public import Mettapedia.Machines.Places.Whnf

/-!
# Generic zero-materialization definitional equality on `Place`s

This module builds a computable, zero-materialization closure-to-closure
definitional equality checker `defEqPlace` over an arbitrary
`Mettapedia.Machines.Places.Backing S B Node` and core weak-head machine
`Mettapedia.Machines.Places.Whnf.HeadService`:

* `ConvService` pairs a core `HeadService` (typically `β`, `ζ`, `bvarZeta`,
  `projBeta`, `ι`, and strict ops without eager outer `δ`) with:
  - an O(1) sound equality shortcut `shared`,
  - lazy height-ordered `δ`-unfolding (`deltaStep`, `unfoldOrder`),
  - optional built-in zero-copy `λ`-`η` via `coreRole` and `denoteAt_weaken`,
  - optional zero-copy `struct`-`η` (`structEta`).
* `peelAppSpine` and `extractLamBody` expose curried application spines and
  `λ`-bodies directly through `openLayer` without materializing target terms.
* `AlgDefEq` specifies algorithmic conversion purely on the target syntax `T`
  (independent of `Place` representation), and `DefEqSpec` packages an abstract
  semantic definitional equality relation with `algDefEq_sound`.
* `defEqPlace` is 100% computable (zero runtime `denoteAt`, zero
  `Classical.choice`), monotone in both `(whnfFuel, fuel)` (`defEqPlace_mono`),
  exact with respect to `AlgDefEq` without normalization assumptions
  (`defEqPlace_iff_alg`), sound against any `DefEqSpec` (`defEqPlace_sound`),
  and plugs directly into `Check.Lift`-style directional casts
  (`defEqPlace_checkLift_sound`, `defEqPlace_lift_judgment`, `defEqPlace_cast`).
* `Controls` instantiates `ConvService` and a complete Scott `D_∞` semantic
  model (`DefEqSpec`) supporting `β`, `ζ`, lazy height-ordered `δ`, `projBeta`
  for `fst`/`snd`, `λ`-`η`, `struct`-`η`, literals, and divergent `Ω`,
  proving four positive controls and two all-fuel negative controls.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.DefEq

open Mettapedia.Machines.Places
open Mettapedia.Machines.Places.Whnf

/-! ## 1. Unfolding order, zero-materialization helpers, and `ConvService` -/

/-- Priority decision for lazy `δ`-unfolding between two WHNF terms. -/
inductive UnfoldChoice where
  | left
  | right
  | both
  | none
  deriving DecidableEq

section Helpers

variable {H T B Node : Type} {S : BindingSyntax H T}

/-- Peel a left-nested `appHead` spine directly on a `Place` via `openLayer`,
returning `(headPlace, argsLeftToRight)` without materializing any term of `T`.
Terminates unconditionally by `placeHeight`. -/
def peelAppSpine [DecidableEq H] (V : Backing S B Node) (appHead : H) (b : B) (d : Nat)
    (p : Place Node H) : Place Node H × List (Place Node H) :=
  match h : openLayer V b d p with
  | .op hd [(0, f), (0, a)] =>
    if hd == appHead then
      have _hlt : placeHeight V b f < placeHeight V b p :=
        openLayer_height_lt V b d p (0, f) (by rw [h]; exact List.mem_cons_self)
      let res := peelAppSpine V appHead b d f
      (res.1, res.2 ++ [a])
    else (p, [])
  | _ => (p, [])
termination_by placeHeight V b p

/-- Pure-syntax counterpart of `peelAppSpine` on `T`. Terminates by `S.nodes`. -/
def peelAppSpineTerm [DecidableEq H] (S : BindingSyntax H T) (appHead : H) (t : T) :
    T × List T :=
  match h : S.split t with
  | .op hd [(0, f), (0, a)] =>
    if hd == appHead then
      have _hlt : S.nodes f < S.nodes t :=
        S.nodes_child_lt h List.mem_cons_self
      let res := peelAppSpineTerm S appHead f
      (res.1, res.2 ++ [a])
    else (t, [])
  | _ => (t, [])
termination_by S.nodes t

theorem peelAppSpine_valid [DecidableEq H] (V : Backing S B Node) (appHead : H)
    (b : B) (d : Nat) {p : Place Node H} (hp : p.Valid S d) :
    let res := peelAppSpine V appHead b d p
    res.1.Valid S d ∧ ∀ a ∈ res.2, a.Valid S d := by
  induction hht : placeHeight V b p using Nat.strongRecOn generalizing p with
  | ind ht ih =>
    rw [peelAppSpine]
    split
    · rename_i hd f a ho
      dsimp only
      split
      · have hf_mem : (0, f) ∈ (openLayer V b d p).fields := by
          rw [ho]; exact List.mem_cons_self
        have ha_mem : (0, a) ∈ (openLayer V b d p).fields := by
          rw [ho]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have hf : f.Valid S d :=
          ⟨openLayer_wf V b d hp.1 _ hf_mem,
           openLayer_wellShaped V b d hp.2 _ hf_mem⟩
        have ha : a.Valid S d :=
          ⟨openLayer_wf V b d hp.1 _ ha_mem,
           openLayer_wellShaped V b d hp.2 _ ha_mem⟩
        have hlt : placeHeight V b f < ht :=
          hht ▸ openLayer_height_lt V b d p (0, f) hf_mem
        have hrec := ih _ hlt hf rfl
        refine ⟨hrec.1, fun q hq => ?_⟩
        rcases List.mem_append.mp hq with hq | hq
        · exact hrec.2 q hq
        · simp only [List.mem_singleton] at hq; subst hq; exact ha
      · exact ⟨hp, fun _ h => nomatch h⟩
    · exact ⟨hp, fun _ h => nomatch h⟩

theorem peelAppSpine_eq_term [DecidableEq H] (V : Backing S B Node) (appHead : H)
    (b : B) (d : Nat) {p : Place Node H} (hp : p.Valid S d) :
    let res := peelAppSpine V appHead b d p
    (Places.denoteAt V b d res.1, res.2.map (Places.denoteAt V b d)) =
      peelAppSpineTerm S appHead (Places.denoteAt V b d p) := by
  induction hht : placeHeight V b p using Nat.strongRecOn generalizing p with
  | ind ht ih =>
    dsimp only
    have hsp := openLayer_denoteAt V b d hp.1 hp.2
    rw [peelAppSpine]
    conv_rhs => rw [peelAppSpineTerm]
    split
    · rename_i hd f a ho
      rw [ho, NodeForm.mapWithBinders] at hsp
      have hsp' : S.split (Places.denoteAt V b d p) =
          .op hd [(0, Places.denoteAt V b d f), (0, Places.denoteAt V b d a)] := by
        simpa using hsp.symm
      by_cases hhd : (hd == appHead) = true
      · rw [ite_eq_left hhd]
        split
        · rename_i hd' ft at_ hst
          rw [hsp'] at hst
          simp only [NodeForm.op.injEq, List.cons.injEq, Prod.mk.injEq, and_true, true_and] at hst
          obtain ⟨rfl, rfl, rfl⟩ := hst
          rw [ite_eq_left hhd]
          have hf_mem : (0, f) ∈ (openLayer V b d p).fields := by
            rw [ho]; exact List.mem_cons_self
          have hf : f.Valid S d :=
            ⟨openLayer_wf V b d hp.1 _ hf_mem,
             openLayer_wellShaped V b d hp.2 _ hf_mem⟩
          have hlt : placeHeight V b f < ht :=
            hht ▸ openLayer_height_lt V b d p (0, f) hf_mem
          have hrec := ih _ hlt hf rfl
          simp only [List.map_append, List.map_cons, List.map_nil]
          have h1 : Places.denoteAt V b d (peelAppSpine V appHead b d f).1 =
              (peelAppSpineTerm S appHead (Places.denoteAt V b d f)).1 :=
            congrArg Prod.fst hrec
          have h2 : (peelAppSpine V appHead b d f).2.map (Places.denoteAt V b d) =
              (peelAppSpineTerm S appHead (Places.denoteAt V b d f)).2 :=
            congrArg Prod.snd hrec
          exact Prod.ext h1 (by rw [h2])
        · rename_i hne
          exact False.elim (hne hd (Places.denoteAt V b d f) (Places.denoteAt V b d a) hsp')
      · rw [ite_eq_right hhd]
        split
        · rename_i hd' ft at_ hst
          rw [hsp'] at hst
          simp only [NodeForm.op.injEq, List.cons.injEq, Prod.mk.injEq, and_true, true_and] at hst
          obtain ⟨rfl, rfl, rfl⟩ := hst
          rw [ite_eq_right hhd]
          rfl
        · rfl
    · rename_i hne_p
      split
      · rename_i hd' ft at_ hst
        rw [← hsp] at hst
        cases ho : openLayer V b d p with
        | bvar _ => simp [ho, NodeForm.mapWithBinders] at hst
        | op hd fs =>
          rw [ho, NodeForm.mapWithBinders] at hst
          cases fs with
          | nil => simp at hst
          | cons kc₁ r₁ =>
            rcases kc₁ with ⟨k₁, f⟩
            cases r₁ with
            | nil => simp at hst
            | cons kc₂ r₂ =>
              rcases kc₂ with ⟨k₂, a⟩
              cases r₂ with
              | cons _ _ => simp at hst
              | nil =>
                simp only [NodeForm.op.injEq, List.map_cons, List.map_nil, List.cons.injEq,
                  Prod.mk.injEq, and_true] at hst
                obtain ⟨rfl, ⟨rfl, _⟩, ⟨rfl, _⟩⟩ := hst
                exact False.elim (hne_p hd f a ho)
      · rfl

theorem peelAppSpineTerm_rebuild [DecidableEq H] (S : BindingSyntax H T) (appHead : H)
    (happ : S.validShape appHead [0, 0]) (t : T) :
    let res := peelAppSpineTerm S appHead t
    applySpineTerm S appHead res.1 res.2 = t := by
  induction hn : S.nodes t using Nat.strongRecOn generalizing t with
  | ind n ih =>
    rw [peelAppSpineTerm]
    split
    · rename_i hd f a hs
      dsimp only
      split
      · rename_i heq
        have hd_eq : hd = appHead := by simpa [beq_iff_eq] using heq
        subst hd_eq
        have hlt : S.nodes f < n := hn ▸ S.nodes_child_lt hs List.mem_cons_self
        have hrec := ih _ hlt f rfl
        rw [applySpineTerm_append, hrec]
        simp only [applySpineTerm_cons, applySpineTerm_nil]
        apply S.split_injective
        rw [S.split_mkNode hd [(0, f), (0, a)] happ, hs]
      · rfl
    · rfl

/-- Extract the 1-binder body place of a `λ`-place directly via `openLayer`
(already opened at depth `d + 1` with zero shifting). -/
def extractLamBody (V : Backing S B Node) (role : H → HeadRole) (b : B) (d : Nat)
    (p : Place Node H) : Option (Place Node H) :=
  match openLayer V b d p with
  | .op h fs =>
    match role h with
    | .lam bodyIdx =>
      match fs[bodyIdx]? with
      | some (1, body) => some body
      | _ => none
    | _ => none
  | .bvar _ => none

/-- Pure-syntax counterpart of `extractLamBody` on `T`. -/
def extractLamBodyTerm (S : BindingSyntax H T) (role : H → HeadRole) (t : T) : Option T :=
  match S.split t with
  | .op h fs =>
    match role h with
    | .lam bodyIdx =>
      match fs[bodyIdx]? with
      | some (1, body) => some body
      | _ => none
    | _ => none
  | .bvar _ => none

theorem extractLamBody_iff (V : Backing S B Node) (role : H → HeadRole) (b : B) (d : Nat)
    {p : Place Node H} (hp : p.Valid S d) :
    match extractLamBody V role b d p with
    | some body =>
      body.Valid S (d + 1) ∧
      extractLamBodyTerm S role (Places.denoteAt V b d p) = some (Places.denoteAt V b (d + 1) body)
    | none =>
      extractLamBodyTerm S role (Places.denoteAt V b d p) = none := by
  have hsp := openLayer_denoteAt V b d hp.1 hp.2
  unfold extractLamBody extractLamBodyTerm
  cases ho : openLayer V b d p with
  | bvar i =>
    rw [ho, NodeForm.mapWithBinders] at hsp
    rw [← hsp]
  | op h fs =>
    rw [ho, NodeForm.mapWithBinders] at hsp
    rw [← hsp]
    dsimp only
    cases hr : role h with
    | app => rfl
    | letE _ _ => rfl
    | other => rfl
    | lam bodyIdx =>
      dsimp only
      rw [List.getElem?_map]
      cases hget : fs[bodyIdx]? with
      | none => rfl
      | some kc =>
        rcases kc with ⟨k, body⟩
        cases k with
        | zero => rfl
        | succ k' =>
          cases k' with
          | succ _ => rfl
          | zero =>
            have hmem : (1, body) ∈ (openLayer V b d p).fields := by
              rw [ho]; exact List.mem_of_getElem? hget
            exact ⟨⟨openLayer_wf V b d hp.1 _ hmem, openLayer_wellShaped V b d hp.2 _ hmem⟩, rfl⟩

end Helpers

/-- Generic conversion service over a pinned `Backing S B Node` and core WHNF
service `coreSvc` (typically excluding eager outer `δ`).

Combines:
* O(1) sound `shared` fast path;
* height-ordered lazy `δ` (`unfoldOrder`, `deltaStep`);
* optional built-in zero-copy `λ`-`η` (`enableLamEta`);
* optional zero-copy `struct`-`η` (`structEta`). -/
structure ConvService {H T B Node : Type} {S : BindingSyntax H T}
    (V : Backing S B Node) (coreRole : H → HeadRole) where
  coreSvc : HeadService V coreRole
  shared : B → Nat → Place Node H → Place Node H → Bool
  deltaStep : B → Nat → Place Node H → Option (Place Node H)
  deltaSourceStep : B → Nat → T → Option T
  unfoldOrder : B → Nat → Place Node H → Place Node H → UnfoldChoice
  sourceUnfoldOrder : B → Nat → T → T → UnfoldChoice
  enableLamEta : Bool
  structEta : B → Nat → Place Node H → Place Node H → Option (List (Place Node H × Place Node H))
  structEtaSource : B → Nat → T → T → Option (List (T × T))
  shared_sound : ∀ b d (p q : Place Node H),
    p.Valid S d → q.Valid S d →
    shared b d p q = true →
    Places.denoteAt V b d p = Places.denoteAt V b d q
  deltaStep_iff : ∀ b d (p : Place Node H),
    p.Valid S d →
    coreSvc.sourceStep b d (Places.denoteAt V b d p) = none →
    match deltaStep b d p with
    | some p' =>
      p'.Valid S d ∧
      deltaSourceStep b d (Places.denoteAt V b d p) = some (Places.denoteAt V b d p')
    | none =>
      deltaSourceStep b d (Places.denoteAt V b d p) = none
  unfoldOrder_eq : ∀ b d (w₁ w₂ : Place Node H),
    w₁.Valid S d → w₂.Valid S d →
    coreSvc.sourceStep b d (Places.denoteAt V b d w₁) = none →
    coreSvc.sourceStep b d (Places.denoteAt V b d w₂) = none →
    unfoldOrder b d w₁ w₂ =
      sourceUnfoldOrder b d (Places.denoteAt V b d w₁) (Places.denoteAt V b d w₂)
  structEta_iff : ∀ b d (w₁ w₂ : Place Node H),
    w₁.Valid S d → w₂.Valid S d →
    coreSvc.sourceStep b d (Places.denoteAt V b d w₁) = none →
    coreSvc.sourceStep b d (Places.denoteAt V b d w₂) = none →
    match structEta b d w₁ w₂ with
    | some pairs =>
      (∀ pq ∈ pairs, pq.1.Valid S d ∧ pq.2.Valid S d) ∧
      structEtaSource b d (Places.denoteAt V b d w₁) (Places.denoteAt V b d w₂) =
        some (pairs.map fun pq => (Places.denoteAt V b d pq.1, Places.denoteAt V b d pq.2))
    | none =>
      structEtaSource b d (Places.denoteAt V b d w₁) (Places.denoteAt V b d w₂) = none

/-! ## 2. Pure-syntax algorithmic conversion (`AlgDefEq`) and semantic `DefEqSpec` -/

section Specification

variable {H T B Node : Type} {S : BindingSyntax H T} {V : Backing S B Node}
  {coreRole : H → HeadRole}

/-- Specification-side algorithmic conversion relation, defined purely on the
target syntax `T` (independent of `Place` representation). -/
inductive AlgDefEq (svc : ConvService V coreRole) (b : B) : Nat → T → T → Prop where
  | refl (d : Nat) (t : T) : AlgDefEq svc b d t t
  | bvar {d i : Nat} {t₁ t₂ w₁ w₂ : T} :
      SourceReduces svc.coreSvc b d t₁ w₁ →
      svc.coreSvc.sourceStep b d w₁ = none →
      SourceReduces svc.coreSvc b d t₂ w₂ →
      svc.coreSvc.sourceStep b d w₂ = none →
      S.split w₁ = .bvar i →
      S.split w₂ = .bvar i →
      AlgDefEq svc b d t₁ t₂
  | struct {d : Nat} {t₁ t₂ w₁ w₂ : T} {h : H} {fs₁ fs₂ : List (Nat × T)} :
      SourceReduces svc.coreSvc b d t₁ w₁ →
      svc.coreSvc.sourceStep b d w₁ = none →
      SourceReduces svc.coreSvc b d t₂ w₂ →
      svc.coreSvc.sourceStep b d w₂ = none →
      S.split w₁ = .op h fs₁ →
      S.split w₂ = .op h fs₂ →
      fs₁.length = fs₂.length →
      (∀ (i : Nat) (x y : Nat × T), fs₁[i]? = some x → fs₂[i]? = some y → x.1 = y.1) →
      (∀ (i : Nat) (x y : Nat × T), fs₁[i]? = some x → fs₂[i]? = some y →
        AlgDefEq svc b (d + x.1) x.2 y.2) →
      AlgDefEq svc b d t₁ t₂
  | deltaLeft {d : Nat} {t₁ t₂ w₁ w₂ w₁' : T} :
      SourceReduces svc.coreSvc b d t₁ w₁ →
      svc.coreSvc.sourceStep b d w₁ = none →
      SourceReduces svc.coreSvc b d t₂ w₂ →
      svc.coreSvc.sourceStep b d w₂ = none →
      svc.sourceUnfoldOrder b d w₁ w₂ = .left →
      svc.deltaSourceStep b d w₁ = some w₁' →
      AlgDefEq svc b d w₁' w₂ →
      AlgDefEq svc b d t₁ t₂
  | deltaRight {d : Nat} {t₁ t₂ w₁ w₂ w₂' : T} :
      SourceReduces svc.coreSvc b d t₁ w₁ →
      svc.coreSvc.sourceStep b d w₁ = none →
      SourceReduces svc.coreSvc b d t₂ w₂ →
      svc.coreSvc.sourceStep b d w₂ = none →
      svc.sourceUnfoldOrder b d w₁ w₂ = .right →
      svc.deltaSourceStep b d w₂ = some w₂' →
      AlgDefEq svc b d w₁ w₂' →
      AlgDefEq svc b d t₁ t₂
  | deltaBoth {d : Nat} {t₁ t₂ w₁ w₂ w₁' w₂' : T} :
      SourceReduces svc.coreSvc b d t₁ w₁ →
      svc.coreSvc.sourceStep b d w₁ = none →
      SourceReduces svc.coreSvc b d t₂ w₂ →
      svc.coreSvc.sourceStep b d w₂ = none →
      svc.sourceUnfoldOrder b d w₁ w₂ = .both →
      svc.deltaSourceStep b d w₁ = some w₁' →
      svc.deltaSourceStep b d w₂ = some w₂' →
      AlgDefEq svc b d w₁' w₂' →
      AlgDefEq svc b d t₁ t₂
  | lamEtaLeft {d : Nat} {t₁ t₂ w₁ w₂ body₁ : T} :
      SourceReduces svc.coreSvc b d t₁ w₁ →
      svc.coreSvc.sourceStep b d w₁ = none →
      SourceReduces svc.coreSvc b d t₂ w₂ →
      svc.coreSvc.sourceStep b d w₂ = none →
      svc.enableLamEta = true →
      extractLamBodyTerm S coreRole w₁ = some body₁ →
      extractLamBodyTerm S coreRole w₂ = none →
      AlgDefEq svc b (d + 1) body₁
        (S.mkNode svc.coreSvc.appHead [(0, S.lift 0 1 w₂), (0, S.mkVar 0)]) →
      AlgDefEq svc b d t₁ t₂
  | lamEtaRight {d : Nat} {t₁ t₂ w₁ w₂ body₂ : T} :
      SourceReduces svc.coreSvc b d t₁ w₁ →
      svc.coreSvc.sourceStep b d w₁ = none →
      SourceReduces svc.coreSvc b d t₂ w₂ →
      svc.coreSvc.sourceStep b d w₂ = none →
      svc.enableLamEta = true →
      extractLamBodyTerm S coreRole w₁ = none →
      extractLamBodyTerm S coreRole w₂ = some body₂ →
      AlgDefEq svc b (d + 1)
        (S.mkNode svc.coreSvc.appHead [(0, S.lift 0 1 w₁), (0, S.mkVar 0)])
        body₂ →
      AlgDefEq svc b d t₁ t₂
  | structEta {d : Nat} {t₁ t₂ w₁ w₂ : T} {pairs : List (T × T)} :
      SourceReduces svc.coreSvc b d t₁ w₁ →
      svc.coreSvc.sourceStep b d w₁ = none →
      SourceReduces svc.coreSvc b d t₂ w₂ →
      svc.coreSvc.sourceStep b d w₂ = none →
      svc.structEtaSource b d w₁ w₂ = some pairs →
      (∀ pq ∈ pairs, AlgDefEq svc b d pq.1 pq.2) →
      AlgDefEq svc b d t₁ t₂

/-- Two terms with the same core WHNF `w` are always related by `AlgDefEq`. -/
theorem algDefEq_of_whnf_eq (svc : ConvService V coreRole) (b : B) {d : Nat} {t₁ t₂ w : T}
    (hr₁ : SourceReduces svc.coreSvc b d t₁ w) (hw₁ : svc.coreSvc.sourceStep b d w = none)
    (hr₂ : SourceReduces svc.coreSvc b d t₂ w) (hw₂ : svc.coreSvc.sourceStep b d w = none) :
    AlgDefEq svc b d t₁ t₂ := by
  cases hs : S.split w with
  | bvar i => exact .bvar hr₁ hw₁ hr₂ hw₂ hs hs
  | op h fs =>
    exact .struct hr₁ hw₁ hr₂ hw₂ hs hs rfl
      (fun _ x y hx hy => by rw [hx] at hy; cases Option.some.inj hy; rfl)
      (fun _ x y hx hy => by rw [hx] at hy; cases Option.some.inj hy; exact .refl (d + x.1) x.2)

/-- Abstract semantic definitional equality specification on target syntax `T`. -/
structure DefEqSpec (svc : ConvService V coreRole) (b : B) where
  Rel : Nat → T → T → Prop
  refl : ∀ d t, Rel d t t
  symm : ∀ {d t₁ t₂}, Rel d t₁ t₂ → Rel d t₂ t₁
  trans : ∀ {d t₁ t₂ t₃}, Rel d t₁ t₂ → Rel d t₂ t₃ → Rel d t₁ t₃
  congr : ∀ {d h} {t₁ t₂ : T} {fs₁ fs₂ : List (Nat × T)},
    S.split t₁ = .op h fs₁ →
    S.split t₂ = .op h fs₂ →
    fs₁.length = fs₂.length →
    (∀ (i : Nat) (x y : Nat × T), fs₁[i]? = some x → fs₂[i]? = some y → x.1 = y.1 ∧ Rel (d + x.1) x.2 y.2) →
    Rel d t₁ t₂
  coreStep_sound : ∀ {d t t'}, svc.coreSvc.sourceStep b d t = some t' → Rel d t t'
  deltaStep_sound : ∀ {d t t'}, svc.deltaSourceStep b d t = some t' → Rel d t t'
  lamEta_sound : svc.enableLamEta = true →
    ∀ {d w₁ w₂ body₁},
      extractLamBodyTerm S coreRole w₁ = some body₁ →
      Rel (d + 1) body₁
        (S.mkNode svc.coreSvc.appHead [(0, S.lift 0 1 w₂), (0, S.mkVar 0)]) →
      Rel d w₁ w₂
  structEta_sound : ∀ {d w₁ w₂ pairs},
    svc.structEtaSource b d w₁ w₂ = some pairs →
    (∀ pq ∈ pairs, Rel d pq.1 pq.2) →
    Rel d w₁ w₂

theorem coreReduces_sound (svc : ConvService V coreRole) (b : B) (spec : DefEqSpec svc b)
    {d : Nat} {t w : T} (hred : SourceReduces svc.coreSvc b d t w) :
    spec.Rel d t w := by
  induction hred with
  | refl => exact spec.refl d t
  | @tail u v _ hstep ih => exact spec.trans ih (spec.coreStep_sound hstep)

/-- Every algorithmic conversion in `AlgDefEq` is semantically sound in every
`DefEqSpec`. -/
theorem algDefEq_sound (svc : ConvService V coreRole) (b : B) (spec : DefEqSpec svc b)
    {d : Nat} {t₁ t₂ : T} (h : AlgDefEq svc b d t₁ t₂) :
    spec.Rel d t₁ t₂ := by
  induction h with
  | refl d t => exact spec.refl d t
  | bvar hr₁ _ hr₂ _ hs₁ hs₂ =>
    have hw : _ = _ := S.split_injective (hs₁.trans hs₂.symm)
    rw [hw] at hr₁
    exact spec.trans (coreReduces_sound svc b spec hr₁)
      (spec.symm (coreReduces_sound svc b spec hr₂))
  | struct hr₁ _ hr₂ _ hs₁ hs₂ hlen hks _ ih =>
    have hw := spec.congr hs₁ hs₂ hlen (fun i x y hx hy => ⟨hks i x y hx hy, ih i x y hx hy⟩)
    exact spec.trans (coreReduces_sound svc b spec hr₁)
      (spec.trans hw (spec.symm (coreReduces_sound svc b spec hr₂)))
  | deltaLeft hr₁ _ hr₂ _ _ hδ _ ih =>
    have hw := spec.trans (spec.deltaStep_sound hδ) ih
    exact spec.trans (coreReduces_sound svc b spec hr₁)
      (spec.trans hw (spec.symm (coreReduces_sound svc b spec hr₂)))
  | deltaRight hr₁ _ hr₂ _ _ hδ _ ih =>
    have hw := spec.trans ih (spec.symm (spec.deltaStep_sound hδ))
    exact spec.trans (coreReduces_sound svc b spec hr₁)
      (spec.trans hw (spec.symm (coreReduces_sound svc b spec hr₂)))
  | deltaBoth hr₁ _ hr₂ _ _ hδ₁ hδ₂ _ ih =>
    have hw := spec.trans (spec.deltaStep_sound hδ₁)
      (spec.trans ih (spec.symm (spec.deltaStep_sound hδ₂)))
    exact spec.trans (coreReduces_sound svc b spec hr₁)
      (spec.trans hw (spec.symm (coreReduces_sound svc b spec hr₂)))
  | lamEtaLeft hr₁ _ hr₂ _ hen hlam₁ _ _ ih =>
    have hw := spec.lamEta_sound hen hlam₁ ih
    exact spec.trans (coreReduces_sound svc b spec hr₁)
      (spec.trans hw (spec.symm (coreReduces_sound svc b spec hr₂)))
  | lamEtaRight hr₁ _ hr₂ _ hen _ hlam₂ _ ih =>
    have hw := spec.symm (spec.lamEta_sound hen hlam₂ (spec.symm ih))
    exact spec.trans (coreReduces_sound svc b spec hr₁)
      (spec.trans hw (spec.symm (coreReduces_sound svc b spec hr₂)))
  | structEta hr₁ _ hr₂ _ hst _ ih =>
    have hw := spec.structEta_sound hst ih
    exact spec.trans (coreReduces_sound svc b spec hr₁)
      (spec.trans hw (spec.symm (coreReduces_sound svc b spec hr₂)))

end Specification

/-! ## 3. Zero-materialization executable checker `defEqPlace` -/

section Checker

variable {H T B Node : Type} {S : BindingSyntax H T} {V : Backing S B Node}
  {coreRole : H → HeadRole}

/-- Lockstep comparison of `(binderCount, childPlace)` lists under `go`. -/
def eqFieldsConv (go : Nat → Place Node H → Place Node H → Bool) (d : Nat) :
    List (Nat × Place Node H) → List (Nat × Place Node H) → Bool
  | [], [] => true
  | (k₁, c₁) :: r₁, (k₂, c₂) :: r₂ =>
    (k₁ == k₂) && go (d + k₁) c₁ c₂ && eqFieldsConv go d r₁ r₂
  | _, _ => false

/-- Pairwise comparison of emitted place pairs under `go`. -/
def eqPairsConv (go : Place Node H → Place Node H → Bool) :
    List (Place Node H × Place Node H) → Bool
  | [] => true
  | (p, q) :: rest => go p q && eqPairsConv go rest

/-- Structural layer comparison step on WHNF places. -/
def defEqStruct [DecidableEq H] (V : Backing S B Node) (b : B)
    (go : Nat → Place Node H → Place Node H → Bool)
    (d : Nat) (w₁ w₂ : Place Node H) : Bool :=
  match openLayer V b d w₁, openLayer V b d w₂ with
  | .bvar i, .bvar j => i == j
  | .op h₁ fs₁, .op h₂ fs₂ =>
    decide (h₁ = h₂) && eqFieldsConv go d fs₁ fs₂
  | _, _ => false

/-- Height-ordered lazy `δ`-unfolding step on WHNF places. -/
def defEqLazyDelta (svc : ConvService V coreRole) (b : B)
    (go : Nat → Place Node H → Place Node H → Bool)
    (d : Nat) (w₁ w₂ : Place Node H) : Bool :=
  match svc.unfoldOrder b d w₁ w₂ with
  | .left =>
    match svc.deltaStep b d w₁ with
    | some w₁' => go d w₁' w₂
    | none => false
  | .right =>
    match svc.deltaStep b d w₂ with
    | some w₂' => go d w₁ w₂'
    | none => false
  | .both =>
    match svc.deltaStep b d w₁, svc.deltaStep b d w₂ with
    | some w₁', some w₂' => go d w₁' w₂'
    | _, _ => false
  | .none => false

/-- Zero-copy `λ`-`η` step on WHNF places. -/
def defEqLamEta (svc : ConvService V coreRole) (b : B)
    (go : Nat → Place Node H → Place Node H → Bool)
    (d : Nat) (w₁ w₂ : Place Node H) : Bool :=
  if !svc.enableLamEta then false
  else
    match extractLamBody V coreRole b d w₁, extractLamBody V coreRole b d w₂ with
    | some body₁, none =>
      go (d + 1) body₁ (.app svc.coreSvc.appHead [w₂, .rigid d])
    | none, some body₂ =>
      go (d + 1) (.app svc.coreSvc.appHead [w₁, .rigid d]) body₂
    | _, _ => false

/-- Zero-copy `struct`-`η` step on WHNF places. -/
def defEqStructEta (svc : ConvService V coreRole) (b : B)
    (go : Nat → Place Node H → Place Node H → Bool)
    (d : Nat) (w₁ w₂ : Place Node H) : Bool :=
  match svc.structEta b d w₁ w₂ with
  | some pairs => eqPairsConv (go d) pairs
  | none => false

/-- Single-layer WHNF conversion step given recursive checker `go`:
tries structural congruence, then height-ordered lazy `δ`, then zero-copy
`λ`-`η`, then zero-copy `struct`-`η`. Zero materialization. -/
def defEqWhnfWith [DecidableEq H] (svc : ConvService V coreRole) (b : B)
    (go : Nat → Place Node H → Place Node H → Bool)
    (d : Nat) (w₁ w₂ : Place Node H) : Bool :=
  defEqStruct V b go d w₁ w₂ ||
  defEqLazyDelta svc b go d w₁ w₂ ||
  defEqLamEta svc b go d w₁ w₂ ||
  defEqStructEta svc b go d w₁ w₂

/-- Zero-materialization closure-to-closure definitional equality checker.
1. O(1) `shared` fast path before WHNF;
2. Core WHNF on both sides (`runWhnf svc.coreSvc`), followed by post-WHNF
   `shared` fast path and `defEqWhnfWith`;
3. Short-circuited total `eqPlaceAt` fallback only when the WHNF branch
   returns `false` (preserving monotonicity and unconditional reflexivity
   even on divergent subterms with distinct `Place` representations). -/
def defEqPlace [DecidableEq H] (svc : ConvService V coreRole) (b : B)
    (whnfFuel : Nat) : Nat → Nat → Place Node H → Place Node H → Bool
  | 0, d, p, q => svc.shared b d p q
  | fuel' + 1, d, p, q =>
    svc.shared b d p q ||
    (match runWhnf svc.coreSvc b d whnfFuel p, runWhnf svc.coreSvc b d whnfFuel q with
     | some w₁, some w₂ =>
       svc.shared b d w₁ w₂ || defEqWhnfWith svc b (defEqPlace svc b whnfFuel fuel') d w₁ w₂
     | _, _ => false) ||
    eqPlaceAt V b d p d q

/-! ## 4. Monotonicity, exact adequacy (`↔`), soundness, and `Check.Lift` bridge -/

theorem eqFieldsConv_mono {go₁ go₂ : Nat → Place Node H → Place Node H → Bool}
    (hmono : ∀ d p q, go₁ d p q = true → go₂ d p q = true)
    (d : Nat) : ∀ fs₁ fs₂, eqFieldsConv go₁ d fs₁ fs₂ = true → eqFieldsConv go₂ d fs₁ fs₂ = true
  | [], [], _ => rfl
  | (k₁, c₁) :: r₁, (k₂, c₂) :: r₂, h => by
    simp only [eqFieldsConv, Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact ⟨⟨h.1.1, hmono _ _ _ h.1.2⟩, eqFieldsConv_mono hmono d r₁ r₂ h.2⟩
  | [], _ :: _, h => by simp [eqFieldsConv] at h
  | _ :: _, [], h => by simp [eqFieldsConv] at h

theorem eqPairsConv_mono {go₁ go₂ : Place Node H → Place Node H → Bool}
    (hmono : ∀ p q, go₁ p q = true → go₂ p q = true) :
    ∀ pairs, eqPairsConv go₁ pairs = true → eqPairsConv go₂ pairs = true
  | [], _ => rfl
  | (p, q) :: rest, h => by
    simp only [eqPairsConv, Bool.and_eq_true] at h ⊢
    exact ⟨hmono p q h.1, eqPairsConv_mono hmono rest h.2⟩

theorem defEqStruct_mono [DecidableEq H] (V : Backing S B Node) (b : B)
    {go₁ go₂ : Nat → Place Node H → Place Node H → Bool}
    (hmono : ∀ d p q, go₁ d p q = true → go₂ d p q = true)
    (d : Nat) (w₁ w₂ : Place Node H)
    (h : defEqStruct V b go₁ d w₁ w₂ = true) :
    defEqStruct V b go₂ d w₁ w₂ = true := by
  unfold defEqStruct at h ⊢
  cases ho₁ : openLayer V b d w₁ <;> cases ho₂ : openLayer V b d w₂ <;>
    simp only [ho₁, ho₂] at h ⊢
  · exact h
  · cases h
  · cases h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨h.1, eqFieldsConv_mono hmono d _ _ h.2⟩

theorem defEqLazyDelta_mono (svc : ConvService V coreRole) (b : B)
    {go₁ go₂ : Nat → Place Node H → Place Node H → Bool}
    (hmono : ∀ d p q, go₁ d p q = true → go₂ d p q = true)
    (d : Nat) (w₁ w₂ : Place Node H)
    (h : defEqLazyDelta svc b go₁ d w₁ w₂ = true) :
    defEqLazyDelta svc b go₂ d w₁ w₂ = true := by
  unfold defEqLazyDelta at h ⊢
  cases hu : svc.unfoldOrder b d w₁ w₂ <;> simp only [hu] at h ⊢
  · cases hδ : svc.deltaStep b d w₁ with
    | none => simp [hδ] at h
    | some w₁' => simp only [hδ] at h ⊢; exact hmono d w₁' w₂ h
  · cases hδ : svc.deltaStep b d w₂ with
    | none => simp [hδ] at h
    | some w₂' => simp only [hδ] at h ⊢; exact hmono d w₁ w₂' h
  · cases hδ₁ : svc.deltaStep b d w₁ with
    | none => simp [hδ₁] at h
    | some w₁' =>
      cases hδ₂ : svc.deltaStep b d w₂ with
      | none => simp [hδ₁, hδ₂] at h
      | some w₂' => simp only [hδ₁, hδ₂] at h ⊢; exact hmono d w₁' w₂' h
  · cases h

theorem defEqLamEta_mono (svc : ConvService V coreRole) (b : B)
    {go₁ go₂ : Nat → Place Node H → Place Node H → Bool}
    (hmono : ∀ d p q, go₁ d p q = true → go₂ d p q = true)
    (d : Nat) (w₁ w₂ : Place Node H)
    (h : defEqLamEta svc b go₁ d w₁ w₂ = true) :
    defEqLamEta svc b go₂ d w₁ w₂ = true := by
  unfold defEqLamEta at h ⊢
  cases hen : svc.enableLamEta with
  | false => simp [hen] at h
  | true =>
    simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hl₁ : extractLamBody V coreRole b d w₁ <;>
      cases hl₂ : extractLamBody V coreRole b d w₂ <;>
      simp only [hl₁, hl₂] at h ⊢
    · cases h
    · exact hmono _ _ _ h
    · exact hmono _ _ _ h
    · cases h

theorem defEqStructEta_mono (svc : ConvService V coreRole) (b : B)
    {go₁ go₂ : Nat → Place Node H → Place Node H → Bool}
    (hmono : ∀ d p q, go₁ d p q = true → go₂ d p q = true)
    (d : Nat) (w₁ w₂ : Place Node H)
    (h : defEqStructEta svc b go₁ d w₁ w₂ = true) :
    defEqStructEta svc b go₂ d w₁ w₂ = true := by
  unfold defEqStructEta at h ⊢
  cases hs : svc.structEta b d w₁ w₂ with
  | none => simp [hs] at h
  | some pairs => simp only [hs] at h ⊢; exact eqPairsConv_mono (hmono d) pairs h

theorem defEqWhnfWith_mono [DecidableEq H] (svc : ConvService V coreRole) (b : B)
    {go₁ go₂ : Nat → Place Node H → Place Node H → Bool}
    (hmono : ∀ d p q, go₁ d p q = true → go₂ d p q = true)
    (d : Nat) (w₁ w₂ : Place Node H)
    (h : defEqWhnfWith svc b go₁ d w₁ w₂ = true) :
    defEqWhnfWith svc b go₂ d w₁ w₂ = true := by
  unfold defEqWhnfWith at h ⊢
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with ((h₁ | h₂) | h₃) | h₄
  · exact .inl (.inl (.inl (defEqStruct_mono V b hmono d w₁ w₂ h₁)))
  · exact .inl (.inl (.inr (defEqLazyDelta_mono svc b hmono d w₁ w₂ h₂)))
  · exact .inl (.inr (defEqLamEta_mono svc b hmono d w₁ w₂ h₃))
  · exact .inr (defEqStructEta_mono svc b hmono d w₁ w₂ h₄)

/-- `defEqPlace` is monotone in BOTH `whnfFuel` and recursion `fuel`. -/
theorem defEqPlace_mono [DecidableEq H] (svc : ConvService V coreRole) (b : B)
    {wf₁ wf₂ f₁ f₂ d : Nat} {p q : Place Node H}
    (hwf : wf₁ ≤ wf₂) (hf : f₁ ≤ f₂)
    (h : defEqPlace svc b wf₁ f₁ d p q = true) :
    defEqPlace svc b wf₂ f₂ d p q = true := by
  induction f₁ generalizing f₂ d p q with
  | zero =>
    simp only [defEqPlace] at h
    cases f₂ with
    | zero => simp [defEqPlace, h]
    | succ f₂' => simp [defEqPlace, h]
  | succ f₁' ih =>
    cases f₂ with
    | zero => omega
    | succ f₂' =>
      have hf' : f₁' ≤ f₂' := Nat.le_of_succ_le_succ hf
      simp only [defEqPlace, Bool.or_eq_true] at h ⊢
      rcases h with (hsh | hwhnf) | heq
      · exact .inl (.inl hsh)
      · refine .inl (.inr ?_)
        cases hr₁ : runWhnf svc.coreSvc b d wf₁ p with
        | none => simp [hr₁] at hwhnf
        | some w₁ =>
          cases hr₂ : runWhnf svc.coreSvc b d wf₁ q with
          | none => simp [hr₁, hr₂] at hwhnf
          | some w₂ =>
            simp only [hr₁, hr₂, Bool.or_eq_true] at hwhnf
            rw [runWhnf_mono svc.coreSvc b d hr₁ hwf, runWhnf_mono svc.coreSvc b d hr₂ hwf]
            simp only [Bool.or_eq_true]
            rcases hwhnf with hshw | hbody
            · exact .inl hshw
            · exact .inr (defEqWhnfWith_mono svc b
                (fun d' p' q' hpq => ih hf' hpq) d w₁ w₂ hbody)
      · exact .inr heq

private theorem eqFieldsConv_iff {go : Nat → Place Node H → Place Node H → Bool} (d : Nat) :
    ∀ fs₁ fs₂,
      eqFieldsConv go d fs₁ fs₂ = true ↔
        fs₁.length = fs₂.length ∧
        ∀ (i : Nat) (x y : Nat × Place Node H),
          fs₁[i]? = some x → fs₂[i]? = some y → x.1 = y.1 ∧ go (d + x.1) x.2 y.2 = true
  | [], [] => by simp [eqFieldsConv]
  | [], _ :: _ => by simp [eqFieldsConv]
  | _ :: _, [] => by simp [eqFieldsConv]
  | (k₁, c₁) :: r₁, (k₂, c₂) :: r₂ => by
    simp only [eqFieldsConv, Bool.and_eq_true, beq_iff_eq, eqFieldsConv_iff d r₁ r₂,
      List.length_cons, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨⟨rfl, hc⟩, hlen, hrest⟩
      refine ⟨hlen, fun i x y hx hy => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
        subst hx; subst hy
        exact ⟨rfl, hc⟩
      | succ j =>
        exact hrest j x y hx hy
    · rintro ⟨hlen, hall⟩
      have h0 := hall 0 (k₁, c₁) (k₂, c₂) rfl rfl
      refine ⟨⟨h0.1, h0.2⟩, hlen, fun j x y hx hy => hall (j + 1) x y hx hy⟩

private theorem eqPairsConv_iff {go : Place Node H → Place Node H → Bool} :
    ∀ pairs, eqPairsConv go pairs = true ↔ ∀ pq ∈ pairs, go pq.1 pq.2 = true
  | [] => by simp [eqPairsConv]
  | (p, q) :: rest => by
    simp only [eqPairsConv, Bool.and_eq_true, eqPairsConv_iff rest, List.mem_cons]
    constructor
    · rintro ⟨hpq, hrest⟩ xy (rfl | hmem)
      · exact hpq
      · exact hrest xy hmem
    · intro hall
      exact ⟨hall (p, q) (.inl rfl), fun xy hmem => hall xy (.inr hmem)⟩

private theorem lamEta_rhs_valid (svc : ConvService V coreRole) (d : Nat)
    {w : Place Node H} (hw : w.Valid S d) :
    (Place.app svc.coreSvc.appHead [w, .rigid d]).Valid S (d + 1) := by
  have happ : S.validShape svc.coreSvc.appHead [0, 0] := (svc.coreSvc.app_shape [0, 0]).mpr rfl
  refine ⟨?_, ?_⟩
  · rw [Place.wf_app]
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Place.wf_mono (Nat.le_succ d) hw.1
    · simp only [List.mem_singleton] at hq; subst hq; rw [Place.wf_rigid]; omega
  · rw [Place.wellShaped_app]
    refine ⟨happ, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hw.2
    · simp only [List.mem_singleton] at hq; subst hq; rw [Place.wellShaped_rigid]; trivial

private theorem lamEta_rhs_denote (svc : ConvService V coreRole) (b : B) (d : Nat)
    {w : Place Node H} (hw : w.Valid S d) :
    Places.denoteAt V b (d + 1) (.app svc.coreSvc.appHead [w, .rigid d]) =
      S.mkNode svc.coreSvc.appHead [(0, S.lift 0 1 (Places.denoteAt V b d w)), (0, S.mkVar 0)] := by
  rw [denoteAt_app]
  simp only [List.map_cons, List.map_nil, denoteAt_rigid, Nat.add_sub_cancel, Nat.sub_self]
  have hwk := denoteAt_weaken V b (Nat.le_succ d) hw.1 hw.2
  rw [show Nat.succ d = d + 1 from rfl, Nat.add_sub_cancel_left] at hwk
  rw [hwk]

/-- **Forward adequacy (no normalization assumption):** every `true` result of
`defEqPlace` on valid places is witnessed by a derivation in `AlgDefEq`. -/
theorem defEqPlace_to_alg [DecidableEq H] (svc : ConvService V coreRole) (b : B)
    (whnfFuel fuel d : Nat) {p q : Place Node H}
    (hp : p.Valid S d) (hq : q.Valid S d)
    (h : defEqPlace svc b whnfFuel fuel d p q = true) :
    AlgDefEq svc b d (Places.denoteAt V b d p) (Places.denoteAt V b d q) := by
  induction fuel generalizing d p q with
  | zero =>
    simp only [defEqPlace] at h
    rw [svc.shared_sound b d p q hp hq h]
    exact .refl d _
  | succ fuel' ih =>
    simp only [defEqPlace, Bool.or_eq_true] at h
    rcases h with (hsh | hwhnf) | heq_p
    · rw [svc.shared_sound b d p q hp hq hsh]
      exact .refl d _
    · cases hr₁ : runWhnf svc.coreSvc b d whnfFuel p with
      | none => simp [hr₁] at hwhnf
      | some w₁ =>
        cases hr₂ : runWhnf svc.coreSvc b d whnfFuel q with
        | none => simp [hr₁, hr₂] at hwhnf
        | some w₂ =>
          simp only [hr₁, hr₂, Bool.or_eq_true] at hwhnf
          obtain ⟨hw₁, hred₁, hnf₁⟩ := whnfPlace_sound svc.coreSvc b d whnfFuel hp hr₁
          obtain ⟨hw₂, hred₂, hnf₂⟩ := whnfPlace_sound svc.coreSvc b d whnfFuel hq hr₂
          rcases hwhnf with hshw | hbody
          · have heq := svc.shared_sound b d w₁ w₂ hw₁ hw₂ hshw
            rw [heq] at hred₁ hnf₁
            exact algDefEq_of_whnf_eq svc b hred₁ hnf₁ hred₂ hnf₂
          · unfold defEqWhnfWith at hbody
            simp only [Bool.or_eq_true] at hbody
            rcases hbody with ((hstruct | hdelta) | heta) | hst_b
            · unfold defEqStruct at hstruct
              have hsp₁ := openLayer_denoteAt V b d hw₁.1 hw₁.2
              have hsp₂ := openLayer_denoteAt V b d hw₂.1 hw₂.2
              cases ho₁ : openLayer V b d w₁ <;> cases ho₂ : openLayer V b d w₂ <;>
                simp only [ho₁, ho₂, Bool.false_eq_true] at hstruct
              · rename_i i j
                have hij : i = j := by simpa [beq_iff_eq] using hstruct
                subst hij
                rw [ho₁, NodeForm.mapWithBinders] at hsp₁
                rw [ho₂, NodeForm.mapWithBinders] at hsp₂
                exact .bvar hred₁ hnf₁ hred₂ hnf₂ hsp₁.symm hsp₂.symm
              · rename_i h₁ fs₁ h₂ fs₂
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hstruct
                obtain ⟨rfl, hfs⟩ := hstruct
                rw [ho₁, NodeForm.mapWithBinders] at hsp₁
                rw [ho₂, NodeForm.mapWithBinders] at hsp₂
                obtain ⟨hlen, hall⟩ := (eqFieldsConv_iff d fs₁ fs₂).mp hfs
                refine .struct hred₁ hnf₁ hred₂ hnf₂ hsp₁.symm hsp₂.symm
                  (by simp [hlen]) ?_ ?_
                · intro idx x y hx hy
                  rw [List.getElem?_map] at hx hy
                  cases hx' : fs₁[idx]? with
                  | none => simp [hx'] at hx
                  | some px =>
                    cases hy' : fs₂[idx]? with
                    | none => simp [hy'] at hy
                    | some py =>
                      rw [hx', Option.map_some, Option.some.injEq] at hx
                      rw [hy', Option.map_some, Option.some.injEq] at hy
                      subst hx; subst hy
                      exact (hall idx px py hx' hy').1
                · intro idx x y hx hy
                  rw [List.getElem?_map] at hx hy
                  cases hx' : fs₁[idx]? with
                  | none => simp [hx'] at hx
                  | some px =>
                    cases hy' : fs₂[idx]? with
                    | none => simp [hy'] at hy
                    | some py =>
                      rw [hx', Option.map_some, Option.some.injEq] at hx
                      rw [hy', Option.map_some, Option.some.injEq] at hy
                      subst hx; subst hy
                      obtain ⟨hk, hrec⟩ := hall idx px py hx' hy'
                      have hmem₁ : px ∈ (openLayer V b d w₁).fields := by
                        rw [ho₁]; exact List.mem_of_getElem? hx'
                      have hmem₂ : py ∈ (openLayer V b d w₂).fields := by
                        rw [ho₂]; exact List.mem_of_getElem? hy'
                      have hv₁ : px.2.Valid S (d + px.1) :=
                        ⟨openLayer_wf V b d hw₁.1 _ hmem₁, openLayer_wellShaped V b d hw₁.2 _ hmem₁⟩
                      have hv₂ : py.2.Valid S (d + px.1) := by
                        rw [hk]
                        exact ⟨openLayer_wf V b d hw₂.1 _ hmem₂,
                          openLayer_wellShaped V b d hw₂.2 _ hmem₂⟩
                      dsimp only
                      rw [← hk]
                      exact ih (d + px.1) hv₁ hv₂ hrec
            · unfold defEqLazyDelta at hdelta
              have hord := svc.unfoldOrder_eq b d w₁ w₂ hw₁ hw₂ hnf₁ hnf₂
              have hδ₁ := svc.deltaStep_iff b d w₁ hw₁ hnf₁
              have hδ₂ := svc.deltaStep_iff b d w₂ hw₂ hnf₂
              cases hu : svc.unfoldOrder b d w₁ w₂ <;> simp only [hu] at hdelta hord
              · cases hs₁ : svc.deltaStep b d w₁ with
                | none => simp [hs₁] at hdelta
                | some w₁' =>
                  simp only [hs₁] at hdelta hδ₁
                  exact .deltaLeft hred₁ hnf₁ hred₂ hnf₂ hord.symm hδ₁.2
                    (ih d hδ₁.1 hw₂ hdelta)
              · cases hs₂ : svc.deltaStep b d w₂ with
                | none => simp [hs₂] at hdelta
                | some w₂' =>
                  simp only [hs₂] at hdelta hδ₂
                  exact .deltaRight hred₁ hnf₁ hred₂ hnf₂ hord.symm hδ₂.2
                    (ih d hw₁ hδ₂.1 hdelta)
              · cases hs₁ : svc.deltaStep b d w₁ with
                | none => simp [hs₁] at hdelta
                | some w₁' =>
                  cases hs₂ : svc.deltaStep b d w₂ with
                  | none => simp [hs₁, hs₂] at hdelta
                  | some w₂' =>
                    simp only [hs₁] at hδ₁
                    simp only [hs₂] at hδ₂
                    simp only [hs₁, hs₂] at hdelta
                    exact .deltaBoth hred₁ hnf₁ hred₂ hnf₂ hord.symm hδ₁.2 hδ₂.2
                      (ih d hδ₁.1 hδ₂.1 hdelta)
              · cases hdelta
            · unfold defEqLamEta at heta
              cases hen : svc.enableLamEta with
              | false => simp [hen] at heta
              | true =>
                simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heta
                have hl₁ := extractLamBody_iff V coreRole b d hw₁
                have hl₂ := extractLamBody_iff V coreRole b d hw₂
                cases he₁ : extractLamBody V coreRole b d w₁ <;>
                  cases he₂ : extractLamBody V coreRole b d w₂ <;>
                  simp only [he₁, he₂] at heta hl₁ hl₂
                · cases heta
                · rename_i body₂
                  have hrec := ih (d + 1) (lamEta_rhs_valid svc d hw₁) hl₂.1 heta
                  rw [lamEta_rhs_denote svc b d hw₁] at hrec
                  exact .lamEtaRight hred₁ hnf₁ hred₂ hnf₂ hen hl₁ hl₂.2 hrec
                · rename_i body₁
                  have hrec := ih (d + 1) hl₁.1 (lamEta_rhs_valid svc d hw₂) heta
                  rw [lamEta_rhs_denote svc b d hw₂] at hrec
                  exact .lamEtaLeft hred₁ hnf₁ hred₂ hnf₂ hen hl₁.2 hl₂ hrec
                · cases heta
            · unfold defEqStructEta at hst_b
              have hst := svc.structEta_iff b d w₁ w₂ hw₁ hw₂ hnf₁ hnf₂
              cases hs : svc.structEta b d w₁ w₂ with
              | none => simp [hs] at hst_b
              | some pairs =>
                simp only [hs] at hst_b hst
                have hall := (eqPairsConv_iff pairs).mp hst_b
                refine .structEta hred₁ hnf₁ hred₂ hnf₂ hst.2 ?_
                intro xy hxy
                obtain ⟨pq, hpq, rfl⟩ := List.mem_map.mp hxy
                obtain ⟨hv₁, hv₂⟩ := hst.1 pq hpq
                exact ih d hv₁ hv₂ (hall pq hpq)
    · have heq := (eqPlaceAt_iff V b hp.1 hp.2 hq.1 hq.2).mp heq_p
      rw [heq]
      exact .refl d _

private theorem exists_fuel_eqFieldsConv [DecidableEq H] (svc : ConvService V coreRole) (b : B)
    (d : Nat) :
    ∀ (fs₁ fs₂ : List (Nat × Place Node H)),
      fs₁.length = fs₂.length →
      (∀ (i : Nat) (x y : Nat × Place Node H),
        fs₁[i]? = some x → fs₂[i]? = some y →
        x.1 = y.1 ∧ ∃ wf f, defEqPlace svc b wf f (d + x.1) x.2 y.2 = true) →
      ∃ wf f, eqFieldsConv (defEqPlace svc b wf f) d fs₁ fs₂ = true
  | [], [], _, _ => ⟨0, 0, rfl⟩
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | (k₁, c₁) :: r₁, (k₂, c₂) :: r₂, hlen, hall => by
    obtain ⟨hk, wf₁, f₁, hhd⟩ := hall 0 (k₁, c₁) (k₂, c₂) rfl rfl
    obtain ⟨wf₂, f₂, htl⟩ := exists_fuel_eqFieldsConv svc b d r₁ r₂
      (Nat.succ.inj hlen) (fun j x y hx hy => hall (j + 1) x y hx hy)
    refine ⟨max wf₁ wf₂, max f₁ f₂, ?_⟩
    simp only [eqFieldsConv, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨hk, defEqPlace_mono svc b (Nat.le_max_left _ _) (Nat.le_max_left _ _) hhd⟩, ?_⟩
    exact eqFieldsConv_mono
      (fun d' p' q' h => defEqPlace_mono svc b (Nat.le_max_right _ _) (Nat.le_max_right _ _) h)
      d r₁ r₂ htl

private theorem exists_fuel_eqPairsConv [DecidableEq H] (svc : ConvService V coreRole) (b : B)
    (d : Nat) :
    ∀ (pairs : List (Place Node H × Place Node H)),
      (∀ pq ∈ pairs, ∃ wf f, defEqPlace svc b wf f d pq.1 pq.2 = true) →
      ∃ wf f, eqPairsConv (defEqPlace svc b wf f d) pairs = true
  | [], _ => ⟨0, 0, rfl⟩
  | (p, q) :: rest, hall => by
    obtain ⟨wf₁, f₁, hhd⟩ := hall (p, q) List.mem_cons_self
    obtain ⟨wf₂, f₂, htl⟩ := exists_fuel_eqPairsConv svc b d rest
      (fun pq hpq => hall pq (List.mem_cons_of_mem _ hpq))
    refine ⟨max wf₁ wf₂, max f₁ f₂, ?_⟩
    simp only [eqPairsConv, Bool.and_eq_true]
    refine ⟨defEqPlace_mono svc b (Nat.le_max_left _ _) (Nat.le_max_left _ _) hhd, ?_⟩
    exact eqPairsConv_mono
      (fun p' q' h => defEqPlace_mono svc b (Nat.le_max_right _ _) (Nat.le_max_right _ _) h)
      rest htl

private theorem defEqPlace_of_whnf_branch [DecidableEq H] (svc : ConvService V coreRole) (b : B)
    {wf₁ wf₂ wf₃ f₃ d : Nat} {p q w₁ w₂ : Place Node H}
    (hr₁ : runWhnf svc.coreSvc b d wf₁ p = some w₁)
    (hr₂ : runWhnf svc.coreSvc b d wf₂ q = some w₂)
    (hbody : defEqWhnfWith svc b (defEqPlace svc b wf₃ f₃) d w₁ w₂ = true) :
    defEqPlace svc b (max (max wf₁ wf₂) wf₃) (f₃ + 1) d p q = true := by
  let wf := max (max wf₁ wf₂) wf₃
  have hwf₁ : wf₁ ≤ wf := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hwf₂ : wf₂ ≤ wf := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hwf₃ : wf₃ ≤ wf := Nat.le_max_right _ _
  have hr₁' := runWhnf_mono svc.coreSvc b d hr₁ hwf₁
  have hr₂' := runWhnf_mono svc.coreSvc b d hr₂ hwf₂
  have hbody' := defEqWhnfWith_mono svc b
    (fun d' p' q' h => defEqPlace_mono svc b hwf₃ (Nat.le_refl f₃) h) d w₁ w₂ hbody
  simp only [defEqPlace, Bool.or_eq_true]
  refine .inl (.inr ?_)
  rw [hr₁', hr₂']
  simp only [Bool.or_eq_true]
  exact .inr hbody'

/-- **Backward adequacy (no normalization assumption):** every `AlgDefEq`
derivation between the denotations of valid places is accepted by `defEqPlace`
for some finite `(whnfFuel, fuel)`. -/
theorem alg_to_defEqPlace [DecidableEq H] (svc : ConvService V coreRole) (b : B)
    {d₀ : Nat} {t₁ t₂ : T} (h : AlgDefEq svc b d₀ t₁ t₂) :
    ∀ (p q : Place Node H), p.Valid S d₀ → q.Valid S d₀ →
      Places.denoteAt V b d₀ p = t₁ → Places.denoteAt V b d₀ q = t₂ →
      ∃ wf f, defEqPlace svc b wf f d₀ p q = true := by
  induction h with
  | refl d t =>
    intro p q hp hq hdp hdq
    refine ⟨0, 1, ?_⟩
    simp only [defEqPlace, Bool.or_eq_true]
    exact .inr ((eqPlaceAt_iff V b hp.1 hp.2 hq.1 hq.2).mpr (hdp.trans hdq.symm))
  | @bvar d i _ _ _ _ hr₁ hnf₁ hr₂ hnf₂ hs₁ hs₂ =>
    intro p q hp hq hdp hdq
    rw [← hdp] at hr₁
    rw [← hdq] at hr₂
    obtain ⟨wf₁, w₁, hrun₁, hw₁, hdw₁⟩ := whnfPlace_complete svc.coreSvc b d hp hr₁ hnf₁
    obtain ⟨wf₂, w₂, hrun₂, hw₂, hdw₂⟩ := whnfPlace_complete svc.coreSvc b d hq hr₂ hnf₂
    have ho₁ : openLayer V b d w₁ = .bvar i := by
      have hsp := openLayer_denoteAt V b d hw₁.1 hw₁.2
      rw [hdw₁, hs₁] at hsp
      cases h : openLayer V b d w₁ <;> simp [h, NodeForm.mapWithBinders] at hsp
      exact congrArg NodeForm.bvar hsp
    have ho₂ : openLayer V b d w₂ = .bvar i := by
      have hsp := openLayer_denoteAt V b d hw₂.1 hw₂.2
      rw [hdw₂, hs₂] at hsp
      cases h : openLayer V b d w₂ <;> simp [h, NodeForm.mapWithBinders] at hsp
      exact congrArg NodeForm.bvar hsp
    have hbody : defEqWhnfWith svc b (defEqPlace svc b 0 0) d w₁ w₂ = true := by
      simp [defEqWhnfWith, defEqStruct, ho₁, ho₂]
    exact ⟨max (max wf₁ wf₂) 0, 1, defEqPlace_of_whnf_branch svc b hrun₁ hrun₂ hbody⟩
  | @struct d _ _ w₁t w₂t h fs₁t fs₂t hr₁ hnf₁ hr₂ hnf₂ hs₁ hs₂ hlen hks _ ih =>
    intro p q hp hq hdp hdq
    rw [← hdp] at hr₁
    rw [← hdq] at hr₂
    obtain ⟨wf₁, w₁, hrun₁, hw₁, hdw₁⟩ := whnfPlace_complete svc.coreSvc b d hp hr₁ hnf₁
    obtain ⟨wf₂, w₂, hrun₂, hw₂, hdw₂⟩ := whnfPlace_complete svc.coreSvc b d hq hr₂ hnf₂
    have hsp₁ := openLayer_denoteAt V b d hw₁.1 hw₁.2
    have hsp₂ := openLayer_denoteAt V b d hw₂.1 hw₂.2
    rw [hdw₁, hs₁] at hsp₁
    rw [hdw₂, hs₂] at hsp₂
    cases ho₁ : openLayer V b d w₁ with
    | bvar _ => simp [ho₁, NodeForm.mapWithBinders] at hsp₁
    | op h₁ fs₁ =>
      cases ho₂ : openLayer V b d w₂ with
      | bvar _ => simp [ho₂, NodeForm.mapWithBinders] at hsp₂
      | op h₂ fs₂ =>
        rw [ho₁, NodeForm.mapWithBinders] at hsp₁
        rw [ho₂, NodeForm.mapWithBinders] at hsp₂
        obtain ⟨rfl, hm₁⟩ := NodeForm.op.inj hsp₁
        obtain ⟨rfl, hm₂⟩ := NodeForm.op.inj hsp₂
        have hlen_p : fs₁.length = fs₂.length := by
          have h1 := congrArg List.length hm₁
          have h2 := congrArg List.length hm₂
          simp only [List.length_map] at h1 h2
          omega
        have hall_p : ∀ (idx : Nat) (x y : Nat × Place Node H),
            fs₁[idx]? = some x → fs₂[idx]? = some y →
            x.1 = y.1 ∧ ∃ wf f, defEqPlace svc b wf f (d + x.1) x.2 y.2 = true := by
          intro idx x y hx hy
          have hxt : fs₁t[idx]? = some (x.1, Places.denoteAt V b (d + x.1) x.2) := by
            rw [← hm₁, List.getElem?_map, hx]; rfl
          have hyt : fs₂t[idx]? = some (y.1, Places.denoteAt V b (d + y.1) y.2) := by
            rw [← hm₂, List.getElem?_map, hy]; rfl
          have hk : x.1 = y.1 := hks idx _ _ hxt hyt
          have hrec := ih idx _ _ hxt hyt
          have hmem₁ : x ∈ (openLayer V b d w₁).fields := by
            rw [ho₁]; exact List.mem_of_getElem? hx
          have hmem₂ : y ∈ (openLayer V b d w₂).fields := by
            rw [ho₂]; exact List.mem_of_getElem? hy
          have hv₁ : x.2.Valid S (d + x.1) :=
            ⟨openLayer_wf V b d hw₁.1 _ hmem₁, openLayer_wellShaped V b d hw₁.2 _ hmem₁⟩
          have hv₂ : y.2.Valid S (d + x.1) := by
            rw [hk]
            exact ⟨openLayer_wf V b d hw₂.1 _ hmem₂, openLayer_wellShaped V b d hw₂.2 _ hmem₂⟩
          refine ⟨hk, hrec x.2 y.2 hv₁ hv₂ rfl ?_⟩
          dsimp only
          rw [hk]
        obtain ⟨wf₃, f₃, hfs⟩ := exists_fuel_eqFieldsConv svc b d fs₁ fs₂ hlen_p hall_p
        have hbody : defEqWhnfWith svc b (defEqPlace svc b wf₃ f₃) d w₁ w₂ = true := by
          simp [defEqWhnfWith, defEqStruct, ho₁, ho₂, hfs]
        exact ⟨max (max wf₁ wf₂) wf₃, f₃ + 1, defEqPlace_of_whnf_branch svc b hrun₁ hrun₂ hbody⟩
  | @deltaLeft d _ _ _ _ _ hr₁ hnf₁ hr₂ hnf₂ hord hδ _ ih =>
    intro p q hp hq hdp hdq
    rw [← hdp] at hr₁
    rw [← hdq] at hr₂
    obtain ⟨wf₁, w₁, hrun₁, hw₁, hdw₁⟩ := whnfPlace_complete svc.coreSvc b d hp hr₁ hnf₁
    obtain ⟨wf₂, w₂, hrun₂, hw₂, hdw₂⟩ := whnfPlace_complete svc.coreSvc b d hq hr₂ hnf₂
    have hord_p := svc.unfoldOrder_eq b d w₁ w₂ hw₁ hw₂ (hdw₁.symm ▸ hnf₁) (hdw₂.symm ▸ hnf₂)
    rw [hdw₁, hdw₂, hord] at hord_p
    have hδ_p := svc.deltaStep_iff b d w₁ hw₁ (hdw₁.symm ▸ hnf₁)
    cases hs₁ : svc.deltaStep b d w₁ with
    | none =>
      simp only [hs₁, hdw₁, hδ] at hδ_p
      cases hδ_p
    | some w₁' =>
      simp only [hs₁, hdw₁, hδ, Option.some.injEq] at hδ_p
      obtain ⟨wf₃, f₃, hrec⟩ := ih w₁' w₂ hδ_p.1 hw₂ hδ_p.2.symm hdw₂
      have hbody : defEqWhnfWith svc b (defEqPlace svc b wf₃ f₃) d w₁ w₂ = true := by
        simp [defEqWhnfWith, defEqLazyDelta, hord_p, hs₁, hrec]
      exact ⟨max (max wf₁ wf₂) wf₃, f₃ + 1, defEqPlace_of_whnf_branch svc b hrun₁ hrun₂ hbody⟩
  | @deltaRight d _ _ _ _ _ hr₁ hnf₁ hr₂ hnf₂ hord hδ _ ih =>
    intro p q hp hq hdp hdq
    rw [← hdp] at hr₁
    rw [← hdq] at hr₂
    obtain ⟨wf₁, w₁, hrun₁, hw₁, hdw₁⟩ := whnfPlace_complete svc.coreSvc b d hp hr₁ hnf₁
    obtain ⟨wf₂, w₂, hrun₂, hw₂, hdw₂⟩ := whnfPlace_complete svc.coreSvc b d hq hr₂ hnf₂
    have hord_p := svc.unfoldOrder_eq b d w₁ w₂ hw₁ hw₂ (hdw₁.symm ▸ hnf₁) (hdw₂.symm ▸ hnf₂)
    rw [hdw₁, hdw₂, hord] at hord_p
    have hδ_p := svc.deltaStep_iff b d w₂ hw₂ (hdw₂.symm ▸ hnf₂)
    cases hs₂ : svc.deltaStep b d w₂ with
    | none =>
      simp only [hs₂, hdw₂, hδ] at hδ_p
      cases hδ_p
    | some w₂' =>
      simp only [hs₂, hdw₂, hδ, Option.some.injEq] at hδ_p
      obtain ⟨wf₃, f₃, hrec⟩ := ih w₁ w₂' hw₁ hδ_p.1 hdw₁ hδ_p.2.symm
      have hbody : defEqWhnfWith svc b (defEqPlace svc b wf₃ f₃) d w₁ w₂ = true := by
        simp [defEqWhnfWith, defEqLazyDelta, hord_p, hs₂, hrec]
      exact ⟨max (max wf₁ wf₂) wf₃, f₃ + 1, defEqPlace_of_whnf_branch svc b hrun₁ hrun₂ hbody⟩
  | @deltaBoth d _ _ _ _ _ _ hr₁ hnf₁ hr₂ hnf₂ hord hδ₁ hδ₂ _ ih =>
    intro p q hp hq hdp hdq
    rw [← hdp] at hr₁
    rw [← hdq] at hr₂
    obtain ⟨wf₁, w₁, hrun₁, hw₁, hdw₁⟩ := whnfPlace_complete svc.coreSvc b d hp hr₁ hnf₁
    obtain ⟨wf₂, w₂, hrun₂, hw₂, hdw₂⟩ := whnfPlace_complete svc.coreSvc b d hq hr₂ hnf₂
    have hord_p := svc.unfoldOrder_eq b d w₁ w₂ hw₁ hw₂ (hdw₁.symm ▸ hnf₁) (hdw₂.symm ▸ hnf₂)
    rw [hdw₁, hdw₂, hord] at hord_p
    have hδ₁_p := svc.deltaStep_iff b d w₁ hw₁ (hdw₁.symm ▸ hnf₁)
    have hδ₂_p := svc.deltaStep_iff b d w₂ hw₂ (hdw₂.symm ▸ hnf₂)
    cases hs₁ : svc.deltaStep b d w₁ with
    | none =>
      simp only [hs₁, hdw₁, hδ₁] at hδ₁_p
      cases hδ₁_p
    | some w₁' =>
      cases hs₂ : svc.deltaStep b d w₂ with
      | none =>
        simp only [hs₂, hdw₂, hδ₂] at hδ₂_p
        cases hδ₂_p
      | some w₂' =>
        simp only [hs₁, hdw₁, hδ₁, Option.some.injEq] at hδ₁_p
        simp only [hs₂, hdw₂, hδ₂, Option.some.injEq] at hδ₂_p
        obtain ⟨wf₃, f₃, hrec⟩ := ih w₁' w₂' hδ₁_p.1 hδ₂_p.1 hδ₁_p.2.symm hδ₂_p.2.symm
        have hbody : defEqWhnfWith svc b (defEqPlace svc b wf₃ f₃) d w₁ w₂ = true := by
          simp [defEqWhnfWith, defEqLazyDelta, hord_p, hs₁, hs₂, hrec]
        exact ⟨max (max wf₁ wf₂) wf₃, f₃ + 1, defEqPlace_of_whnf_branch svc b hrun₁ hrun₂ hbody⟩
  | @lamEtaLeft d _ _ _ _ _ hr₁ hnf₁ hr₂ hnf₂ hen hlam₁ hlam₂ _ ih =>
    intro p q hp hq hdp hdq
    rw [← hdp] at hr₁
    rw [← hdq] at hr₂
    obtain ⟨wf₁, w₁, hrun₁, hw₁, hdw₁⟩ := whnfPlace_complete svc.coreSvc b d hp hr₁ hnf₁
    obtain ⟨wf₂, w₂, hrun₂, hw₂, hdw₂⟩ := whnfPlace_complete svc.coreSvc b d hq hr₂ hnf₂
    have hl₁ := extractLamBody_iff V coreRole b d hw₁
    have hl₂ := extractLamBody_iff V coreRole b d hw₂
    cases he₁ : extractLamBody V coreRole b d w₁ with
    | none =>
      simp only [he₁, hdw₁, hlam₁] at hl₁
      cases hl₁
    | some body₁ =>
      cases he₂ : extractLamBody V coreRole b d w₂ with
      | some body₂ =>
        simp only [he₂, hdw₂, hlam₂] at hl₂
        cases hl₂.2
      | none =>
        simp only [he₁, hdw₁, hlam₁, Option.some.injEq] at hl₁
        obtain ⟨wf₃, f₃, hrec⟩ := ih body₁ (.app svc.coreSvc.appHead [w₂, .rigid d])
          hl₁.1 (lamEta_rhs_valid svc d hw₂) hl₁.2.symm
          (by rw [lamEta_rhs_denote svc b d hw₂, hdw₂])
        have hbody : defEqWhnfWith svc b (defEqPlace svc b wf₃ f₃) d w₁ w₂ = true := by
          simp [defEqWhnfWith, defEqLamEta, hen, he₁, he₂, hrec]
        exact ⟨max (max wf₁ wf₂) wf₃, f₃ + 1, defEqPlace_of_whnf_branch svc b hrun₁ hrun₂ hbody⟩
  | @lamEtaRight d _ _ _ _ _ hr₁ hnf₁ hr₂ hnf₂ hen hlam₁ hlam₂ _ ih =>
    intro p q hp hq hdp hdq
    rw [← hdp] at hr₁
    rw [← hdq] at hr₂
    obtain ⟨wf₁, w₁, hrun₁, hw₁, hdw₁⟩ := whnfPlace_complete svc.coreSvc b d hp hr₁ hnf₁
    obtain ⟨wf₂, w₂, hrun₂, hw₂, hdw₂⟩ := whnfPlace_complete svc.coreSvc b d hq hr₂ hnf₂
    have hl₁ := extractLamBody_iff V coreRole b d hw₁
    have hl₂ := extractLamBody_iff V coreRole b d hw₂
    cases he₁ : extractLamBody V coreRole b d w₁ with
    | some body₁ =>
      simp only [he₁, hdw₁, hlam₁] at hl₁
      cases hl₁.2
    | none =>
      cases he₂ : extractLamBody V coreRole b d w₂ with
      | none =>
        simp only [he₂, hdw₂, hlam₂] at hl₂
        cases hl₂
      | some body₂ =>
        simp only [he₂, hdw₂, hlam₂, Option.some.injEq] at hl₂
        obtain ⟨wf₃, f₃, hrec⟩ := ih (.app svc.coreSvc.appHead [w₁, .rigid d]) body₂
          (lamEta_rhs_valid svc d hw₁) hl₂.1
          (by rw [lamEta_rhs_denote svc b d hw₁, hdw₁]) hl₂.2.symm
        have hbody : defEqWhnfWith svc b (defEqPlace svc b wf₃ f₃) d w₁ w₂ = true := by
          simp [defEqWhnfWith, defEqLamEta, hen, he₁, he₂, hrec]
        exact ⟨max (max wf₁ wf₂) wf₃, f₃ + 1, defEqPlace_of_whnf_branch svc b hrun₁ hrun₂ hbody⟩
  | @structEta d _ _ _ _ pairs hr₁ hnf₁ hr₂ hnf₂ hst _ ih =>
    intro p q hp hq hdp hdq
    rw [← hdp] at hr₁
    rw [← hdq] at hr₂
    obtain ⟨wf₁, w₁, hrun₁, hw₁, hdw₁⟩ := whnfPlace_complete svc.coreSvc b d hp hr₁ hnf₁
    obtain ⟨wf₂, w₂, hrun₂, hw₂, hdw₂⟩ := whnfPlace_complete svc.coreSvc b d hq hr₂ hnf₂
    have hst_p := svc.structEta_iff b d w₁ w₂ hw₁ hw₂ (hdw₁.symm ▸ hnf₁) (hdw₂.symm ▸ hnf₂)
    cases hs : svc.structEta b d w₁ w₂ with
    | none =>
      simp only [hs, hdw₁, hdw₂, hst] at hst_p
      cases hst_p
    | some pairsP =>
      simp only [hs, hdw₁, hdw₂, hst, Option.some.injEq] at hst_p
      have hall_p : ∀ pq ∈ pairsP, ∃ wf f, defEqPlace svc b wf f d pq.1 pq.2 = true := by
        intro pq hpq
        have hmem : (Places.denoteAt V b d pq.1, Places.denoteAt V b d pq.2) ∈ pairs := by
          rw [hst_p.2]
          exact List.mem_map.mpr ⟨pq, hpq, rfl⟩
        obtain ⟨hv₁, hv₂⟩ := hst_p.1 pq hpq
        exact ih _ hmem pq.1 pq.2 hv₁ hv₂ rfl rfl
      obtain ⟨wf₃, f₃, hpairs⟩ := exists_fuel_eqPairsConv svc b d pairsP hall_p
      have hbody : defEqWhnfWith svc b (defEqPlace svc b wf₃ f₃) d w₁ w₂ = true := by
        simp [defEqWhnfWith, defEqStructEta, hs, hpairs]
      exact ⟨max (max wf₁ wf₂) wf₃, f₃ + 1, defEqPlace_of_whnf_branch svc b hrun₁ hrun₂ hbody⟩

/-- **Exact conversion adequacy (no normalization assumption):**
`defEqPlace` accepts valid places `(p, q)` at depth `d` for some finite fuel
`(whnfFuel, fuel)` if and only if their denotations satisfy `AlgDefEq`. -/
theorem defEqPlace_iff_alg [DecidableEq H] (svc : ConvService V coreRole) (b : B)
    (d : Nat) {p q : Place Node H} (hp : p.Valid S d) (hq : q.Valid S d) :
    (∃ wf f, defEqPlace svc b wf f d p q = true) ↔
    AlgDefEq svc b d (Places.denoteAt V b d p) (Places.denoteAt V b d q) := by
  constructor
  · rintro ⟨wf, f, h⟩
    exact defEqPlace_to_alg svc b wf f d hp hq h
  · intro halg
    exact alg_to_defEqPlace svc b halg p q hp hq rfl rfl

/-- **Semantic soundness of `defEqPlace`:** any `true` return on valid places
implies semantic equivalence in every `DefEqSpec`. -/
theorem defEqPlace_sound [DecidableEq H] (svc : ConvService V coreRole) (b : B)
    (spec : DefEqSpec svc b) (whnfFuel fuel d : Nat) {p q : Place Node H}
    (hp : p.Valid S d) (hq : q.Valid S d)
    (h : defEqPlace svc b whnfFuel fuel d p q = true) :
    spec.Rel d (Places.denoteAt V b d p) (Places.denoteAt V b d q) :=
  algDefEq_sound svc b spec (defEqPlace_to_alg svc b whnfFuel fuel d hp hq h)

/-- **Bridge to `DirectionalCast`'s `Check.Lift`:** whenever `spec.Rel d`
refines a conversion-lifting relation `LiftRel` (such as
`Check.Lift ext pg E eqs U safety Γ`), `defEqPlace svc b whnfFuel fuel d`
plugs directly into `DirectionalCast.place_cast_sound` and
`DirectionalCast.place_consume_cast_openLayer`. -/
theorem defEqPlace_checkLift_sound [DecidableEq H] (svc : ConvService V coreRole) (b : B)
    (spec : DefEqSpec svc b) {d : Nat} {LiftRel : T → T → Prop}
    (hrefine : ∀ t₁ t₂, spec.Rel d t₁ t₂ → LiftRel t₁ t₂)
    (whnfFuel fuel : Nat) :
    ∀ p q : Place Node H, p.Valid S d → q.Valid S d →
      defEqPlace svc b whnfFuel fuel d p q = true →
      LiftRel (Places.denoteAt V b d p) (Places.denoteAt V b d q) :=
  fun _ _ hp hq h => hrefine _ _ (defEqPlace_sound svc b spec whnfFuel fuel d hp hq h)

/-- Judgment-casting form of `defEqPlace_checkLift_sound` matching
`Check.Lift` (`∀ x y, J x y t₁ → J x y t₂`) definitionally. -/
theorem defEqPlace_lift_judgment [DecidableEq H] (svc : ConvService V coreRole) (b : B)
    (spec : DefEqSpec svc b) {d : Nat} {J : T → T → T → Prop}
    (hcast : ∀ t₁ t₂, spec.Rel d t₁ t₂ → ∀ x y, J x y t₁ → J x y t₂)
    (whnfFuel fuel : Nat) :
    ∀ p q : Place Node H, p.Valid S d → q.Valid S d →
      defEqPlace svc b whnfFuel fuel d p q = true →
      ∀ x y, J x y (Places.denoteAt V b d p) → J x y (Places.denoteAt V b d q) :=
  defEqPlace_checkLift_sound svc b spec hcast whnfFuel fuel

/-- Direct directional type cast driven by `defEqPlace`. -/
theorem defEqPlace_cast [DecidableEq H] (svc : ConvService V coreRole) (b : B)
    (spec : DefEqSpec svc b) {d : Nat} {J : T → T → T → Prop}
    (hcast : ∀ t₁ t₂, spec.Rel d t₁ t₂ → ∀ x y, J x y t₁ → J x y t₂)
    {whnfFuel fuel : Nat} {x y : T} {inferredPlace expectedPlace : Place Node H}
    (hinf : inferredPlace.Valid S d) (hexp : expectedPlace.Valid S d)
    (hchild : J x y (Places.denoteAt V b d inferredPlace))
    (hconv : defEqPlace svc b whnfFuel fuel d inferredPlace expectedPlace = true) :
    J x y (Places.denoteAt V b d expectedPlace) :=
  defEqPlace_lift_judgment svc b spec hcast whnfFuel fuel
    inferredPlace expectedPlace hinf hexp hconv x y hchild

end Checker

/-! ## 5. Concrete nontrivial controls and Scott `D_∞` semantic model -/

namespace Controls

/-! ### 5.1 Concrete syntax `ConvTerm` with `λ`, `let`, lazy `δ`, pairs (`fst`/`snd`), and literals -/

inductive ConvTerm where
  | var (idx : Nat)
  | app (f a : ConvTerm)
  | lam (body : ConvTerm)
  | letE (val body : ConvTerm)
  | const (id : Nat)
  | mkPair (a b : ConvTerm)
  | fst (p : ConvTerm)
  | snd (p : ConvTerm)
  | lit (n : Nat)
  deriving DecidableEq

inductive ConvHead where
  | app
  | lam
  | letE
  | const (id : Nat)
  | mkPair
  | fst
  | snd
  | lit (n : Nat)
  deriving DecidableEq

def convValidShape : ConvHead → List Nat → Prop
  | .app, bs => bs = [0, 0]
  | .lam, bs => bs = [1]
  | .letE, bs => bs = [0, 1]
  | .const _, bs => bs = []
  | .mkPair, bs => bs = [0, 0]
  | .fst, bs => bs = [0]
  | .snd, bs => bs = [0]
  | .lit _, bs => bs = []

def convSplit : ConvTerm → NodeForm ConvHead ConvTerm
  | .var i => .bvar i
  | .app f a => .op .app [(0, f), (0, a)]
  | .lam b => .op .lam [(1, b)]
  | .letE v b => .op .letE [(0, v), (1, b)]
  | .const id => .op (.const id) []
  | .mkPair a b => .op .mkPair [(0, a), (0, b)]
  | .fst p => .op .fst [(0, p)]
  | .snd p => .op .snd [(0, p)]
  | .lit n => .op (.lit n) []

def convMkNode : ConvHead → List (Nat × ConvTerm) → ConvTerm
  | .app, [(0, f), (0, a)] => .app f a
  | .lam, [(1, b)] => .lam b
  | .letE, [(0, v), (1, b)] => .letE v b
  | .const id, [] => .const id
  | .mkPair, [(0, a), (0, b)] => .mkPair a b
  | .fst, [(0, p)] => .fst p
  | .snd, [(0, p)] => .snd p
  | .lit n, [] => .lit n
  | _, _ => .lit 0

def convNodes : ConvTerm → Nat
  | .var _ | .const _ | .lit _ => 1
  | .lam b | .fst b | .snd b => convNodes b + 1
  | .app f a | .letE f a | .mkPair f a => convNodes f + convNodes a + 1

def convLift (c n : Nat) : ConvTerm → ConvTerm
  | .var i => .var (if i < c then i else i + n)
  | .app f a => .app (convLift c n f) (convLift c n a)
  | .lam b => .lam (convLift (c + 1) n b)
  | .letE v b => .letE (convLift c n v) (convLift (c + 1) n b)
  | .const id => .const id
  | .mkPair a b => .mkPair (convLift c n a) (convLift c n b)
  | .fst p => .fst (convLift c n p)
  | .snd p => .snd (convLift c n p)
  | .lit k => .lit k

def convSubst (σ : Nat → ConvTerm) : ConvTerm → ConvTerm
  | .var i => σ i
  | .app f a => .app (convSubst σ f) (convSubst σ a)
  | .lam b => .lam (convSubst (upN convLift ConvTerm.var 1 σ) b)
  | .letE v b => .letE (convSubst σ v) (convSubst (upN convLift ConvTerm.var 1 σ) b)
  | .const id => .const id
  | .mkPair a b => .mkPair (convSubst σ a) (convSubst σ b)
  | .fst p => .fst (convSubst σ p)
  | .snd p => .snd (convSubst σ p)
  | .lit k => .lit k

def convSyntax : BindingSyntax ConvHead ConvTerm where
  validShape := convValidShape
  mkVar := ConvTerm.var
  mkNode := convMkNode
  split := convSplit
  split_injective := by
    intro x y h
    cases x <;> cases y <;> simp [convSplit] at h
    all_goals first | exact congrArg _ h | (obtain ⟨rfl, rfl⟩ := h; rfl)
  split_valid := by
    intro t h fs hs
    cases t <;> simp [convSplit] at hs
    all_goals (obtain ⟨rfl, rfl⟩ := hs; rfl)
  split_mkVar _ := rfl
  split_mkNode := by
    intro h fs hv
    cases h <;> simp [convValidShape] at hv
    · rcases fs with _ | ⟨⟨k₁, f⟩, _ | ⟨⟨k₂, a⟩, _ | _⟩⟩ <;> simp at hv
      obtain ⟨rfl, rfl⟩ := hv; rfl
    · rcases fs with _ | ⟨⟨k₁, b⟩, _ | _⟩ <;> simp at hv
      subst hv; rfl
    · rcases fs with _ | ⟨⟨k₁, v⟩, _ | ⟨⟨k₂, b⟩, _ | _⟩⟩ <;> simp at hv
      obtain ⟨rfl, rfl⟩ := hv; rfl
    · cases fs with | nil => rfl | cons _ _ => simp at hv
    · rcases fs with _ | ⟨⟨k₁, a⟩, _ | ⟨⟨k₂, b⟩, _ | _⟩⟩ <;> simp at hv
      obtain ⟨rfl, rfl⟩ := hv; rfl
    · rcases fs with _ | ⟨⟨k₁, p⟩, _ | _⟩ <;> simp at hv
      subst hv; rfl
    · rcases fs with _ | ⟨⟨k₁, p⟩, _ | _⟩ <;> simp at hv
      subst hv; rfl
    · cases fs with | nil => rfl | cons _ _ => simp at hv
  nodes := convNodes
  nodes_lt := by
    intro t
    cases t <;> simp [convSplit, NodeForm.fields, convNodes]
  lift := convLift
  subst := convSubst
  split_lift := by
    intro c n t
    cases t <;> rfl
  split_subst := by
    intro σ t
    cases t <;> rfl

/-- Environment supplying lazy `δ` definitions with unfolding heights. -/
structure ConvEnv where
  consts : Nat → Option ConvTerm
  height : Nat → Nat

def convBacking : Backing convSyntax ConvEnv ConvTerm where
  denoteNode _ t := t
  inspect _ t := convSplit t
  inspect_sound _ t := NodeForm.map_id (convSplit t)

def convCoreRole : ConvHead → HeadRole
  | .app => .app
  | .lam => .lam 0
  | .letE => .letE 0 1
  | _ => .other

/-- Core WHNF step: `β`, `ζ`, and `projBeta` for `fst`/`snd`, WITHOUT eager `δ`. -/
def convCoreStep (_env : ConvEnv) (_d : Nat) : ConvTerm → Option ConvTerm
  | .letE val body => some (convSyntax.inst0 body val)
  | .fst p =>
    match convCoreStep _env _d p with
    | some p' => some (.fst p')
    | none =>
      match p with
      | .mkPair a _ => some a
      | _ => none
  | .snd p =>
    match convCoreStep _env _d p with
    | some p' => some (.snd p')
    | none =>
      match p with
      | .mkPair _ b => some b
      | _ => none
  | .app (.lam body) a => some (convSyntax.inst0 body a)
  | .app f a =>
    match convCoreStep _env _d f with
    | some f' => some (.app f' a)
    | none => none
  | _ => none

def convCoreDemand (env : ConvEnv) (d : Nat) (p : Place ConvTerm ConvHead)
    (frames : List (Frame ConvTerm ConvHead)) :
    Option (Place ConvTerm ConvHead × Frame ConvTerm ConvHead × List (Frame ConvTerm ConvHead)) :=
  match openLayer convBacking env d p with
  | .op .fst [(0, s)] => some (s, .strictF .fst [] [], frames)
  | .op .snd [(0, s)] => some (s, .strictF .snd [] [], frames)
  | _ => none

def convCoreFireStrict (env : ConvEnv) (d : Nat) :
    ConvHead → List (Place ConvTerm ConvHead) → Option (Place ConvTerm ConvHead)
  | .fst, [w] =>
    match openLayer convBacking env d w with
    | .op .mkPair [(0, a), (0, _)] => some a
    | _ => none
  | .snd, [w] =>
    match openLayer convBacking env d w with
    | .op .mkPair [(0, _), (0, b)] => some b
    | _ => none
  | _, _ => none

private theorem conv_denoteAt_clos_nil (env : ConvEnv) (d : Nat) (t : ConvTerm) :
    Places.denoteAt convBacking env d (.clos t [] d) = t := by
  rw [denoteAt_clos]
  simpa [convBacking, Nat.sub_self] using convSyntax.subst_id t

private theorem conv_clos_nil_valid (d : Nat) (t : ConvTerm) :
    (Place.clos (H := ConvHead) t [] d).Valid convSyntax d :=
  ⟨by rw [Place.wf_clos]; exact ⟨Nat.le_refl d, fun _ h => nomatch h⟩,
   by rw [Place.wellShaped_clos]; intro _ h; cases h⟩

private theorem convSyntax_mkNode (h : ConvHead) (fs : List (Nat × ConvTerm)) :
    convSyntax.mkNode h fs = convMkNode h fs := rfl

private theorem convSyntax_nodes (t : ConvTerm) :
    convSyntax.nodes t = convNodes t := rfl

private theorem convCoreStep_app_ne_lam (env : ConvEnv) (d : Nat) {f a : ConvTerm}
    (hnl : ∀ b, f ≠ .lam b) :
    convCoreStep env d (.app f a) =
      match convCoreStep env d f with
      | some f' => some (.app f' a)
      | none => none := by
  cases f with
  | lam b => exact absurd rfl (hnl b)
  | _ => rfl

private theorem convCoreStep_stuck_spine (env : ConvEnv) (d : Nat) {t : ConvTerm}
    (hwhnf : convCoreStep env d t = none) (hnl : ∀ b, t ≠ .lam b)
    (args : List ConvTerm) :
    convCoreStep env d (applySpineTerm convSyntax .app t args) = none := by
  induction args generalizing t with
  | nil => exact hwhnf
  | cons a rest ih =>
    rw [applySpineTerm_cons]
    apply ih
    · change convCoreStep env d (.app t a) = none
      rw [convCoreStep_app_ne_lam env d hnl, hwhnf]
    · intro b h; cases h

private theorem conv_denoteAt_of_openLayer_op {env : ConvEnv} {d : Nat}
    {p : Place ConvTerm ConvHead} (hp : p.Valid convSyntax d) {h : ConvHead}
    {fs : List (Nat × Place ConvTerm ConvHead)}
    (ho : openLayer convBacking env d p = .op h fs) :
    convSplit (Places.denoteAt convBacking env d p) =
      .op h (fs.map fun kc => (kc.1, Places.denoteAt convBacking env (d + kc.1) kc.2)) := by
  have hs := openLayer_denoteAt convBacking env d hp.1 hp.2
  rw [ho, NodeForm.mapWithBinders] at hs
  exact hs.symm

private theorem convCoreStep_fst (env : ConvEnv) (d : Nat) (p : ConvTerm) :
    convCoreStep env d (.fst p) =
      match convCoreStep env d p with
      | some p' => some (.fst p')
      | none =>
        match p with
        | .mkPair a _ => some a
        | _ => none := rfl

private theorem convCoreStep_snd (env : ConvEnv) (d : Nat) (p : ConvTerm) :
    convCoreStep env d (.snd p) =
      match convCoreStep env d p with
      | some p' => some (.snd p')
      | none =>
        match p with
        | .mkPair _ b => some b
        | _ => none := rfl

private theorem conv_fst_strictReady (env : ConvEnv) (d : Nat) :
    StrictFrameReady convBacking .app (fun _ => false) convCoreStep convCoreFireStrict
      env d .fst [] [] := by
  refine ⟨?_, ?_⟩
  · intro t t' hstep
    simp only [rebuildStrictTerm, Bool.false_eq_true, ↓reduceIte,
      List.reverse_nil, List.map_nil, List.nil_append, List.map_cons, convSyntax_mkNode, convMkNode]
    rw [convCoreStep_fst, hstep]
  · intro w hw hwhnf
    simp only [List.reverse_nil, List.nil_append, convCoreFireStrict]
    cases ho : openLayer convBacking env d w with
    | bvar i =>
      intro extra
      have hsp := openLayer_denoteAt convBacking env d hw.1 hw.2
      rw [ho, NodeForm.mapWithBinders] at hsp
      have hw_eq : Places.denoteAt convBacking env d w = .var i :=
        convSyntax.split_injective hsp.symm
      simp only [rebuildStrictTerm, Bool.false_eq_true, ↓reduceIte,
        List.map_singleton, convSyntax_mkNode, convMkNode]
      apply convCoreStep_stuck_spine env d
      · rw [convCoreStep_fst, hwhnf, hw_eq]
      · intro _ h; cases h
    | op hd fs =>
      have hsp := conv_denoteAt_of_openLayer_op hw ho
      have hvalid := convSyntax.split_valid _ _ _ hsp
      cases hd with
      | mkPair =>
        have hfs : fs.map Prod.fst = [0, 0] := by
          simpa [convSyntax, convValidShape, List.map_map, Function.comp_def] using hvalid
        rcases fs with _ | ⟨⟨k₁, a⟩, _ | ⟨⟨k₂, b⟩, _ | _⟩⟩ <;> simp at hfs
        obtain ⟨rfl, rfl⟩ := hfs
        have ha_mem : (0, a) ∈ (openLayer convBacking env d w).fields := by
          rw [ho]; exact List.mem_cons_self
        have ha : a.Valid convSyntax d :=
          ⟨openLayer_wf convBacking env d hw.1 _ ha_mem,
           openLayer_wellShaped convBacking env d hw.2 _ ha_mem⟩
        have hw_eq : Places.denoteAt convBacking env d w =
            .mkPair (Places.denoteAt convBacking env d a) (Places.denoteAt convBacking env d b) :=
          convSyntax.split_injective hsp
        refine ⟨ha, ?_⟩
        simp only [rebuildStrictTerm, Bool.false_eq_true, ↓reduceIte,
          List.map_singleton, convSyntax_mkNode, convMkNode]
        rw [convCoreStep_fst, hwhnf, hw_eq]
      | _ =>
        intro extra
        have hnotpair : ∀ a b, Places.denoteAt convBacking env d w ≠ .mkPair a b := by
          intro a b heq; rw [heq] at hsp; simp [convSplit] at hsp
        simp only [rebuildStrictTerm, Bool.false_eq_true, ↓reduceIte,
          List.map_singleton, convSyntax_mkNode, convMkNode]
        apply convCoreStep_stuck_spine env d
        · rw [convCoreStep_fst, hwhnf]
          cases hw' : Places.denoteAt convBacking env d w with
          | mkPair a b => exact absurd hw' (hnotpair a b)
          | _ => rfl
        · intro _ h; cases h

private theorem conv_snd_strictReady (env : ConvEnv) (d : Nat) :
    StrictFrameReady convBacking .app (fun _ => false) convCoreStep convCoreFireStrict
      env d .snd [] [] := by
  refine ⟨?_, ?_⟩
  · intro t t' hstep
    simp only [rebuildStrictTerm, Bool.false_eq_true, ↓reduceIte,
      List.reverse_nil, List.map_nil, List.nil_append, List.map_cons, convSyntax_mkNode, convMkNode]
    rw [convCoreStep_snd, hstep]
  · intro w hw hwhnf
    simp only [List.reverse_nil, List.nil_append, convCoreFireStrict]
    cases ho : openLayer convBacking env d w with
    | bvar i =>
      intro extra
      have hsp := openLayer_denoteAt convBacking env d hw.1 hw.2
      rw [ho, NodeForm.mapWithBinders] at hsp
      have hw_eq : Places.denoteAt convBacking env d w = .var i :=
        convSyntax.split_injective hsp.symm
      simp only [rebuildStrictTerm, Bool.false_eq_true, ↓reduceIte,
        List.map_singleton, convSyntax_mkNode, convMkNode]
      apply convCoreStep_stuck_spine env d
      · rw [convCoreStep_snd, hwhnf, hw_eq]
      · intro _ h; cases h
    | op hd fs =>
      have hsp := conv_denoteAt_of_openLayer_op hw ho
      have hvalid := convSyntax.split_valid _ _ _ hsp
      cases hd with
      | mkPair =>
        have hfs : fs.map Prod.fst = [0, 0] := by
          simpa [convSyntax, convValidShape, List.map_map, Function.comp_def] using hvalid
        rcases fs with _ | ⟨⟨k₁, a⟩, _ | ⟨⟨k₂, b⟩, _ | _⟩⟩ <;> simp at hfs
        obtain ⟨rfl, rfl⟩ := hfs
        have hb_mem : (0, b) ∈ (openLayer convBacking env d w).fields := by
          rw [ho]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have hb : b.Valid convSyntax d :=
          ⟨openLayer_wf convBacking env d hw.1 _ hb_mem,
           openLayer_wellShaped convBacking env d hw.2 _ hb_mem⟩
        have hw_eq : Places.denoteAt convBacking env d w =
            .mkPair (Places.denoteAt convBacking env d a) (Places.denoteAt convBacking env d b) :=
          convSyntax.split_injective hsp
        refine ⟨hb, ?_⟩
        simp only [rebuildStrictTerm, Bool.false_eq_true, ↓reduceIte,
          List.map_singleton, convSyntax_mkNode, convMkNode]
        rw [convCoreStep_snd, hwhnf, hw_eq]
      | _ =>
        intro extra
        have hnotpair : ∀ a b, Places.denoteAt convBacking env d w ≠ .mkPair a b := by
          intro a b heq; rw [heq] at hsp; simp [convSplit] at hsp
        simp only [rebuildStrictTerm, Bool.false_eq_true, ↓reduceIte,
          List.map_singleton, convSyntax_mkNode, convMkNode]
        apply convCoreStep_stuck_spine env d
        · rw [convCoreStep_snd, hwhnf]
          cases hw' : Places.denoteAt convBacking env d w with
          | mkPair a b => exact absurd hw' (hnotpair a b)
          | _ => rfl
        · intro _ h; cases h

/-- Core WHNF `HeadService` for `ConvTerm`: `β`, `ζ`, and `projBeta` (`fst`/`snd`),
deliberately excluding `δ` so `ConvService` unfolds definitions lazily. -/
def convCoreService : HeadService convBacking convCoreRole where
  appHead := .app
  isCurried _ := false
  sourceStep := convCoreStep
  fireHead _ _ _ := none
  demand := convCoreDemand
  fireStrict := convCoreFireStrict
  role_app := by intro h; cases h <;> simp [convCoreRole]
  app_shape := by intro bs; rfl
  lam_shape := by
    intro h bodyIdx bs hr hs
    cases h <;> simp [convCoreRole] at hr
    subst hr
    simp [convSyntax, convValidShape] at hs
    subst hs; rfl
  letE_shape := by
    intro h valIdx bodyIdx bs hr hs
    cases h <;> simp [convCoreRole] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp [convSyntax, convValidShape] at hs
    subst hs; exact ⟨rfl, rfl⟩
  sourceStep_beta := by
    intro env d f a h fs bodyIdx body hsp hr hget
    cases h <;> simp [convCoreRole] at hr
    subst hr
    cases f <;> simp [convSyntax, convSplit] at hsp
    subst hsp
    simp at hget; subst hget; rfl
  sourceStep_lam_whnf := by
    intro env d t h fs bodyIdx hsp hr
    cases h <;> simp [convCoreRole] at hr
    cases t <;> simp [convSyntax, convSplit] at hsp
    rfl
  sourceStep_zeta := by
    intro env d t h fs valIdx bodyIdx val body hsp hr hgv hgb
    cases h <;> simp [convCoreRole] at hr
    obtain ⟨rfl, rfl⟩ := hr
    cases t <;> simp [convSyntax, convSplit] at hsp
    subst hsp
    simp at hgv hgb; subst hgv; subst hgb; rfl
  sourceStep_app_cong := by
    intro env d f f' a hstep
    have hnl : ∀ b, f ≠ .lam b := by
      intro b heq; subst heq; simp [convCoreStep] at hstep
    change convCoreStep env d (.app f a) = some (.app f' a)
    rw [convCoreStep_app_ne_lam env d hnl, hstep]
  fireHead_bvar_sound := by intro _ _ _ _ h; cases h
  fireHead_bvar_none := by
    intro env d i _ args
    apply convCoreStep_stuck_spine env d rfl (fun _ h => by cases h)
  fireHead_op_sound := by intro _ _ _ _ _ _ _ _ _ h; cases h
  demand_some := by
    intro env d p h fs frames focus frame rest hp ho _ _ hframes hdem
    have hsp := conv_denoteAt_of_openLayer_op hp ho
    simp only [convCoreDemand, ho] at hdem
    cases h with
    | fst =>
      rcases fs with _ | ⟨⟨k₁, s⟩, _ | _⟩
      · simp at hdem
      · cases k₁ with
        | succ _ => simp at hdem
        | zero =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hdem
          obtain ⟨rfl, rfl, rfl⟩ := hdem
          have hs_mem : (0, s) ∈ (openLayer convBacking env d p).fields := by
            rw [ho]; exact List.mem_cons_self
          have hs : s.Valid convSyntax d :=
            ⟨openLayer_wf convBacking env d hp.1 _ hs_mem,
             openLayer_wellShaped convBacking env d hp.2 _ hs_mem⟩
          have hp_eq : Places.denoteAt convBacking env d p =
              .fst (Places.denoteAt convBacking env d s) :=
            convSyntax.split_injective hsp
          refine ⟨hs, ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), rfl,
            conv_fst_strictReady env d⟩, hframes, ?_, ?_⟩
          · simp [WhnfState.denoteAt, wrapFrames_cons, wrapFrame, rebuildStrictTerm,
              convSyntax_mkNode, convMkNode, hp_eq]
          · apply demand_budget_lt_direct
            simp [convSyntax_nodes, hp_eq, convNodes]
      · simp at hdem
    | snd =>
      rcases fs with _ | ⟨⟨k₁, s⟩, _ | _⟩
      · simp at hdem
      · cases k₁ with
        | succ _ => simp at hdem
        | zero =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hdem
          obtain ⟨rfl, rfl, rfl⟩ := hdem
          have hs_mem : (0, s) ∈ (openLayer convBacking env d p).fields := by
            rw [ho]; exact List.mem_cons_self
          have hs : s.Valid convSyntax d :=
            ⟨openLayer_wf convBacking env d hp.1 _ hs_mem,
             openLayer_wellShaped convBacking env d hp.2 _ hs_mem⟩
          have hp_eq : Places.denoteAt convBacking env d p =
              .snd (Places.denoteAt convBacking env d s) :=
            convSyntax.split_injective hsp
          refine ⟨hs, ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), rfl,
            conv_snd_strictReady env d⟩, hframes, ?_, ?_⟩
          · simp [WhnfState.denoteAt, wrapFrames_cons, wrapFrame, rebuildStrictTerm,
              convSyntax_mkNode, convMkNode, hp_eq]
          · apply demand_budget_lt_direct
            simp [convSyntax_nodes, hp_eq, convNodes]
      · simp at hdem
    | _ => simp at hdem
  demand_none := by
    intro env d p h fs frames hp ho hr _ _ hdem
    have hsp := conv_denoteAt_of_openLayer_op hp ho
    have hvalid := convSyntax.split_valid _ _ _ hsp
    simp only [convCoreDemand, ho] at hdem
    cases h with
    | app | lam | letE => simp [convCoreRole] at hr
    | fst =>
      have hfs : fs.map Prod.fst = [0] := by
        simpa [convSyntax, convValidShape, List.map_map, Function.comp_def] using hvalid
      rcases fs with _ | ⟨⟨k₁, s⟩, _ | _⟩ <;> simp at hfs
      subst hfs; simp at hdem
    | snd =>
      have hfs : fs.map Prod.fst = [0] := by
        simpa [convSyntax, convValidShape, List.map_map, Function.comp_def] using hvalid
      rcases fs with _ | ⟨⟨k₁, s⟩, _ | _⟩ <;> simp at hfs
      subst hfs; simp at hdem
    | const id =>
      have hfs : fs = [] := by
        cases fs with | nil => rfl | cons _ _ => simp [convSyntax, convValidShape] at hvalid
      subst hfs
      have hp_eq : Places.denoteAt convBacking env d p = .const id :=
        convSyntax.split_injective hsp
      rw [hp_eq]
      exact convCoreStep_stuck_spine env d rfl (fun _ h => by cases h) _
    | mkPair =>
      have hfs : fs.map Prod.fst = [0, 0] := by
        simpa [convSyntax, convValidShape, List.map_map, Function.comp_def] using hvalid
      rcases fs with _ | ⟨⟨k₁, a⟩, _ | ⟨⟨k₂, b⟩, _ | _⟩⟩ <;> simp at hfs
      obtain ⟨rfl, rfl⟩ := hfs
      have hp_eq : Places.denoteAt convBacking env d p =
          .mkPair (Places.denoteAt convBacking env d a) (Places.denoteAt convBacking env d b) :=
        convSyntax.split_injective hsp
      rw [hp_eq]
      exact convCoreStep_stuck_spine env d rfl (fun _ h => by cases h) _
    | lit n =>
      have hfs : fs = [] := by
        cases fs with | nil => rfl | cons _ _ => simp [convSyntax, convValidShape] at hvalid
      subst hfs
      have hp_eq : Places.denoteAt convBacking env d p = .lit n :=
        convSyntax.split_injective hsp
      rw [hp_eq]
      exact convCoreStep_stuck_spine env d rfl (fun _ h => by cases h) _

/-! ### 5.2 Lazy `δ`, height-ordered unfolding, `shared`, and zero-copy `struct`-`η` -/

/-- O(1) sound handle/rigid shortcut on `Place ConvTerm ConvHead`: matches
identical closed closures and identical rigids without running WHNF, while
leaving synthetic `.app` wrappers to structural descent. -/
def convShared (_env : ConvEnv) (_d : Nat) :
    Place ConvTerm ConvHead → Place ConvTerm ConvHead → Bool
  | .clos n₁ [] o₁, .clos n₂ [] o₂ => (o₁ == o₂) && (n₁ == n₂)
  | .rigid l₁, .rigid l₂ => l₁ == l₂
  | _, _ => false

/-- Extract a reducible spine-head constant id from a `Place` via `peelAppSpine`
and `openLayer` (zero materialization). -/
def convHeadDeltaHeight (env : ConvEnv) (d : Nat) (p : Place ConvTerm ConvHead) : Option Nat :=
  let res := peelAppSpine convBacking .app env d p
  match openLayer convBacking env d res.1 with
  | .op (.const id) [] =>
    match env.consts id with
    | some _ => some (env.height id)
    | none => none
  | _ => none

/-- Pure-syntax counterpart of `convHeadDeltaHeight` on `ConvTerm`. -/
def convHeadDeltaHeightTerm (env : ConvEnv) (t : ConvTerm) : Option Nat :=
  let res := peelAppSpineTerm convSyntax .app t
  match convSplit res.1 with
  | .op (.const id) [] =>
    match env.consts id with
    | some _ => some (env.height id)
    | none => none
  | _ => none

/-- Height-ordered unfolding comparator. -/
def compareHeights : Option Nat → Option Nat → UnfoldChoice
  | some h₁, some h₂ =>
    if h₁ > h₂ then .left else if h₂ > h₁ then .right else .both
  | some _, none => .left
  | none, some _ => .right
  | none, none => .none

def convUnfoldOrder (env : ConvEnv) (d : Nat)
    (w₁ w₂ : Place ConvTerm ConvHead) : UnfoldChoice :=
  compareHeights (convHeadDeltaHeight env d w₁) (convHeadDeltaHeight env d w₂)

def convSourceUnfoldOrder (env : ConvEnv) (_d : Nat) (w₁ w₂ : ConvTerm) : UnfoldChoice :=
  compareHeights (convHeadDeltaHeightTerm env w₁) (convHeadDeltaHeightTerm env w₂)

/-- Single-step zero-materialization lazy `δ` unfolding on a WHNF `Place`
(unfolds spine-head constants `const id a₁ ... aₙ ↦ val a₁ ... aₙ`). -/
def convDeltaStep (env : ConvEnv) (d : Nat) (p : Place ConvTerm ConvHead) :
    Option (Place ConvTerm ConvHead) :=
  let res := peelAppSpine convBacking .app env d p
  match openLayer convBacking env d res.1 with
  | .op (.const id) [] =>
    (env.consts id).map fun rhs => applySpinePlace .app (.clos rhs [] d) res.2
  | _ => none

/-- Pure-syntax counterpart of `convDeltaStep`. -/
def convDeltaSourceStep (env : ConvEnv) (_d : Nat) (t : ConvTerm) : Option ConvTerm :=
  let res := peelAppSpineTerm convSyntax .app t
  match convSplit res.1 with
  | .op (.const id) [] =>
    (env.consts id).map fun rhs => applySpineTerm convSyntax .app rhs res.2
  | _ => none

/-- Zero-copy `struct`-`η` for pairs: when one side opens to `mkPair a b` and
the other side `q` does not, emit `[(a, fst q), (b, snd q)]` (or symmetric) at
depth `d`. -/
def convStructEta (env : ConvEnv) (d : Nat) (w₁ w₂ : Place ConvTerm ConvHead) :
    Option (List (Place ConvTerm ConvHead × Place ConvTerm ConvHead)) :=
  match openLayer convBacking env d w₁, openLayer convBacking env d w₂ with
  | .op .mkPair [(0, _), (0, _)], .op .mkPair _ => none
  | .op .mkPair [(0, a), (0, b)], _ =>
    some [(a, .app .fst [w₂]), (b, .app .snd [w₂])]
  | _, .op .mkPair [(0, a), (0, b)] =>
    some [(.app .fst [w₁], a), (.app .snd [w₁], b)]
  | _, _ => none

/-- Pure-syntax counterpart of `convStructEta`. -/
def convStructEtaSource (_env : ConvEnv) (_d : Nat) (w₁ w₂ : ConvTerm) :
    Option (List (ConvTerm × ConvTerm)) :=
  match convSplit w₁, convSplit w₂ with
  | .op .mkPair [(0, _), (0, _)], .op .mkPair _ => none
  | .op .mkPair [(0, a), (0, b)], _ =>
    some [(a, .fst w₂), (b, .snd w₂)]
  | _, .op .mkPair [(0, a), (0, b)] =>
    some [(.fst w₁, a), (.snd w₁, b)]
  | _, _ => none

private theorem convHeadDeltaHeight_eq (env : ConvEnv) (d : Nat)
    {p : Place ConvTerm ConvHead} (hp : p.Valid convSyntax d) :
    convHeadDeltaHeight env d p = convHeadDeltaHeightTerm env (Places.denoteAt convBacking env d p) := by
  unfold convHeadDeltaHeight convHeadDeltaHeightTerm
  dsimp only
  have hpeel := peelAppSpine_eq_term convBacking .app env d hp
  have hval := peelAppSpine_valid convBacking .app env d hp
  have hfst : Places.denoteAt convBacking env d (peelAppSpine convBacking .app env d p).1 =
      (peelAppSpineTerm convSyntax .app (Places.denoteAt convBacking env d p)).1 :=
    congrArg Prod.fst hpeel
  have hsp : (openLayer convBacking env d (peelAppSpine convBacking .app env d p).1).mapWithBinders
      (fun k c => Places.denoteAt convBacking env (d + k) c) =
      convSplit (Places.denoteAt convBacking env d (peelAppSpine convBacking .app env d p).1) :=
    openLayer_denoteAt convBacking env d hval.1.1 hval.1.2
  rw [← hfst]
  cases ho : openLayer convBacking env d (peelAppSpine convBacking .app env d p).1 with
  | bvar i =>
    rw [ho, NodeForm.mapWithBinders] at hsp
    rw [← hsp]
  | op hd fs =>
    rw [ho, NodeForm.mapWithBinders] at hsp
    rw [← hsp]
    cases hd <;> cases fs <;> rfl

/-- Complete `ConvService` over `ConvTerm` with core WHNF (`β`, `ζ`, `fst`/`snd`),
O(1) `shared`, lazy height-ordered `δ`, built-in zero-copy `λ`-`η`, and
zero-copy `struct`-`η`. -/
def convService : ConvService convBacking convCoreRole where
  coreSvc := convCoreService
  shared := convShared
  deltaStep := convDeltaStep
  deltaSourceStep := convDeltaSourceStep
  unfoldOrder := convUnfoldOrder
  sourceUnfoldOrder := convSourceUnfoldOrder
  enableLamEta := true
  structEta := convStructEta
  structEtaSource := convStructEtaSource
  shared_sound := by
    intro env d p q _ _ h
    cases p with
    | clos n₁ e₁ o₁ =>
      cases q with
      | clos n₂ e₂ o₂ =>
        cases e₁ with
        | nil =>
          cases e₂ with
          | nil =>
            simp only [convShared, Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨rfl, rfl⟩ := h
            rfl
          | cons _ _ => simp [convShared] at h
        | cons _ _ => simp [convShared] at h
      | _ => simp [convShared] at h
    | rigid l₁ =>
      cases q with
      | rigid l₂ =>
        simp only [convShared, beq_iff_eq] at h
        subst h; rfl
      | _ => simp [convShared] at h
    | app _ _ => simp [convShared] at h
  deltaStep_iff := by
    intro env d p hp _
    unfold convDeltaStep convDeltaSourceStep
    dsimp only
    have hpeel := peelAppSpine_eq_term convBacking .app env d hp
    have hval := peelAppSpine_valid convBacking .app env d hp
    have hfst : Places.denoteAt convBacking env d (peelAppSpine convBacking .app env d p).1 =
        (peelAppSpineTerm convSyntax .app (Places.denoteAt convBacking env d p)).1 :=
      congrArg Prod.fst hpeel
    have hsnd : (peelAppSpine convBacking .app env d p).2.map (Places.denoteAt convBacking env d) =
        (peelAppSpineTerm convSyntax .app (Places.denoteAt convBacking env d p)).2 :=
      congrArg Prod.snd hpeel
    have hsp : (openLayer convBacking env d (peelAppSpine convBacking .app env d p).1).mapWithBinders
        (fun k c => Places.denoteAt convBacking env (d + k) c) =
        convSplit (Places.denoteAt convBacking env d (peelAppSpine convBacking .app env d p).1) :=
      openLayer_denoteAt convBacking env d hval.1.1 hval.1.2
    rw [← hfst, ← hsnd]
    cases ho : openLayer convBacking env d (peelAppSpine convBacking .app env d p).1 with
    | bvar i =>
      rw [ho, NodeForm.mapWithBinders] at hsp
      rw [← hsp]
    | op hd fs =>
      rw [ho, NodeForm.mapWithBinders] at hsp
      cases hd with
      | const id =>
        cases fs with
        | cons _ _ =>
          rw [← hsp]; rfl
        | nil =>
          dsimp only
          cases hc : env.consts id with
          | none =>
            dsimp only [Option.map_none]
            rw [← hsp]; simp [hc]
          | some rhs =>
            dsimp only [Option.map_some]
            refine ⟨applySpinePlace_valid (S := convSyntax) (appHead := .app) rfl
              (conv_clos_nil_valid d rhs) hval.2, ?_⟩
            rw [← hsp]
            simp only [List.map_nil, hc, Option.map_some, denoteAt_applySpinePlace,
              conv_denoteAt_clos_nil]
      | _ =>
        rw [← hsp]
  unfoldOrder_eq := by
    intro env d w₁ w₂ hw₁ hw₂ _ _
    unfold convUnfoldOrder convSourceUnfoldOrder
    rw [convHeadDeltaHeight_eq env d hw₁, convHeadDeltaHeight_eq env d hw₂]
  structEta_iff := by
    intro env d w₁ w₂ hw₁ hw₂ _ _
    have hsp₁ : (openLayer convBacking env d w₁).mapWithBinders
        (fun k c => Places.denoteAt convBacking env (d + k) c) =
        convSplit (Places.denoteAt convBacking env d w₁) :=
      openLayer_denoteAt convBacking env d hw₁.1 hw₁.2
    have hsp₂ : (openLayer convBacking env d w₂).mapWithBinders
        (fun k c => Places.denoteAt convBacking env (d + k) c) =
        convSplit (Places.denoteAt convBacking env d w₂) :=
      openLayer_denoteAt convBacking env d hw₂.1 hw₂.2
    have hmkFst : ∀ w : Place ConvTerm ConvHead, w.Valid convSyntax d →
        (Place.app .fst [w]).Valid convSyntax d := fun w hw =>
      ⟨by rw [Place.wf_app]; intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact hw.1,
       by rw [Place.wellShaped_app]; exact ⟨rfl, fun q hq => by
         simp only [List.mem_singleton] at hq; subst hq; exact hw.2⟩⟩
    have hmkSnd : ∀ w : Place ConvTerm ConvHead, w.Valid convSyntax d →
        (Place.app .snd [w]).Valid convSyntax d := fun w hw =>
      ⟨by rw [Place.wf_app]; intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact hw.1,
       by rw [Place.wellShaped_app]; exact ⟨rfl, fun q hq => by
         simp only [List.mem_singleton] at hq; subst hq; exact hw.2⟩⟩
    unfold convStructEta convStructEtaSource
    cases ho₁ : openLayer convBacking env d w₁ with
    | bvar i₁ =>
      rw [ho₁, NodeForm.mapWithBinders] at hsp₁
      cases ho₂ : openLayer convBacking env d w₂ with
      | bvar i₂ =>
        rw [ho₂, NodeForm.mapWithBinders] at hsp₂
        rw [← hsp₁, ← hsp₂]
      | op h₂ fs₂ =>
        rw [ho₂, NodeForm.mapWithBinders] at hsp₂
        cases h₂ with
        | mkPair =>
          have hval₂ := convSyntax.split_valid _ _ _ hsp₂.symm
          have hfs₂ : fs₂.map Prod.fst = [0, 0] := by
            simpa [convSyntax, convValidShape, List.map_map, Function.comp_def] using hval₂
          rcases fs₂ with _ | ⟨⟨k₁, a⟩, _ | ⟨⟨k₂, b⟩, _ | _⟩⟩ <;> simp at hfs₂
          obtain ⟨rfl, rfl⟩ := hfs₂
          have ha_mem : (0, a) ∈ (openLayer convBacking env d w₂).fields := by
            rw [ho₂]; exact List.mem_cons_self
          have hb_mem : (0, b) ∈ (openLayer convBacking env d w₂).fields := by
            rw [ho₂]; exact List.mem_cons_of_mem _ List.mem_cons_self
          have ha : a.Valid convSyntax d :=
            ⟨openLayer_wf convBacking env d hw₂.1 _ ha_mem,
             openLayer_wellShaped convBacking env d hw₂.2 _ ha_mem⟩
          have hb : b.Valid convSyntax d :=
            ⟨openLayer_wf convBacking env d hw₂.1 _ hb_mem,
             openLayer_wellShaped convBacking env d hw₂.2 _ hb_mem⟩
          refine ⟨fun pq hpq => ?_, ?_⟩
          · rcases List.mem_cons.mp hpq with rfl | hpq
            · exact ⟨hmkFst w₁ hw₁, ha⟩
            · simp only [List.mem_singleton] at hpq; subst hpq; exact ⟨hmkSnd w₁ hw₁, hb⟩
          · rw [← hsp₁, ← hsp₂]
            simp [denoteAt_app, convSyntax_mkNode, convMkNode]
        | _ =>
          rw [← hsp₁, ← hsp₂]
    | op h₁ fs₁ =>
      rw [ho₁, NodeForm.mapWithBinders] at hsp₁
      cases h₁ with
      | mkPair =>
        have hval₁ := convSyntax.split_valid _ _ _ hsp₁.symm
        have hfs₁ : fs₁.map Prod.fst = [0, 0] := by
          simpa [convSyntax, convValidShape, List.map_map, Function.comp_def] using hval₁
        rcases fs₁ with _ | ⟨⟨k₁, a⟩, _ | ⟨⟨k₂, b⟩, _ | _⟩⟩ <;> simp at hfs₁
        obtain ⟨rfl, rfl⟩ := hfs₁
        have ha_mem : (0, a) ∈ (openLayer convBacking env d w₁).fields := by
          rw [ho₁]; exact List.mem_cons_self
        have hb_mem : (0, b) ∈ (openLayer convBacking env d w₁).fields := by
          rw [ho₁]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have ha : a.Valid convSyntax d :=
          ⟨openLayer_wf convBacking env d hw₁.1 _ ha_mem,
           openLayer_wellShaped convBacking env d hw₁.2 _ ha_mem⟩
        have hb : b.Valid convSyntax d :=
          ⟨openLayer_wf convBacking env d hw₁.1 _ hb_mem,
           openLayer_wellShaped convBacking env d hw₁.2 _ hb_mem⟩
        cases ho₂ : openLayer convBacking env d w₂ with
        | bvar i₂ =>
          rw [ho₂, NodeForm.mapWithBinders] at hsp₂
          refine ⟨fun pq hpq => ?_, ?_⟩
          · rcases List.mem_cons.mp hpq with rfl | hpq
            · exact ⟨ha, hmkFst w₂ hw₂⟩
            · simp only [List.mem_singleton] at hpq; subst hpq; exact ⟨hb, hmkSnd w₂ hw₂⟩
          · rw [← hsp₁, ← hsp₂]
            simp [denoteAt_app, convSyntax_mkNode, convMkNode]
        | op h₂ fs₂ =>
          rw [ho₂, NodeForm.mapWithBinders] at hsp₂
          cases h₂ with
          | mkPair =>
            rw [← hsp₁, ← hsp₂]
            simp
          | _ =>
            refine ⟨fun pq hpq => ?_, ?_⟩
            · rcases List.mem_cons.mp hpq with rfl | hpq
              · exact ⟨ha, hmkFst w₂ hw₂⟩
              · simp only [List.mem_singleton] at hpq; subst hpq; exact ⟨hb, hmkSnd w₂ hw₂⟩
            · rw [← hsp₁, ← hsp₂]
              simp [denoteAt_app, convSyntax_mkNode, convMkNode]
      | _ =>
        cases ho₂ : openLayer convBacking env d w₂ with
        | bvar i₂ =>
          rw [ho₂, NodeForm.mapWithBinders] at hsp₂
          rw [← hsp₁, ← hsp₂]
        | op h₂ fs₂ =>
          rw [ho₂, NodeForm.mapWithBinders] at hsp₂
          cases h₂ with
          | mkPair =>
            have hval₂ := convSyntax.split_valid _ _ _ hsp₂.symm
            have hfs₂ : fs₂.map Prod.fst = [0, 0] := by
              simpa [convSyntax, convValidShape, List.map_map, Function.comp_def] using hval₂
            rcases fs₂ with _ | ⟨⟨k₁, a⟩, _ | ⟨⟨k₂, b⟩, _ | _⟩⟩ <;> simp at hfs₂
            obtain ⟨rfl, rfl⟩ := hfs₂
            have ha_mem : (0, a) ∈ (openLayer convBacking env d w₂).fields := by
              rw [ho₂]; exact List.mem_cons_self
            have hb_mem : (0, b) ∈ (openLayer convBacking env d w₂).fields := by
              rw [ho₂]; exact List.mem_cons_of_mem _ List.mem_cons_self
            have ha : a.Valid convSyntax d :=
              ⟨openLayer_wf convBacking env d hw₂.1 _ ha_mem,
               openLayer_wellShaped convBacking env d hw₂.2 _ ha_mem⟩
            have hb : b.Valid convSyntax d :=
              ⟨openLayer_wf convBacking env d hw₂.1 _ hb_mem,
               openLayer_wellShaped convBacking env d hw₂.2 _ hb_mem⟩
            refine ⟨fun pq hpq => ?_, ?_⟩
            · rcases List.mem_cons.mp hpq with rfl | hpq
              · exact ⟨hmkFst w₁ hw₁, ha⟩
              · simp only [List.mem_singleton] at hpq; subst hpq; exact ⟨hmkSnd w₁ hw₁, hb⟩
            · rw [← hsp₁, ← hsp₂]
              simp [denoteAt_app, convSyntax_mkNode, convMkNode]
          | _ =>
            rw [← hsp₁, ← hsp₂]

/-- Diverging self-application `Ω = (λ x. x x) (λ x. x x)`. -/
def omegaTerm : ConvTerm :=
  .app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.var 0)))

/-- Sample lazy-`δ` environment with distinct heights:
* `const 0` (`f`, height `1`): unfolds to `Ω` (tests that lazy `δ` skips unfolding
  when structural + `shared` already succeed!);
* `const 1` (`id`, height `1`): unfolds to `λ x. x`;
* `const 2` (`idAlias`, height `2` > `1`): unfolds to `const 1`;
* `const 3` (`constZero`, height `2`): unfolds to `λ _. lit 0`. -/
def sampleConvEnv : ConvEnv where
  consts
    | 0 => some omegaTerm
    | 1 => some (.lam (.var 0))
    | 2 => some (.const 1)
    | 3 => some (.lam (.lit 0))
    | _ => none
  height
    | 0 => 1
    | 1 => 1
    | 2 => 2
    | 3 => 2
    | _ => 0

/-! ### 5.3 Scott `D_∞` semantic model for `β + ζ + δ + projBeta + λ-η + struct-η` -/

namespace ScottModel

/-- A `Nat`-complete lattice (`ω`-lubs over arbitrary `Nat`-indexed families). -/
structure OmegaLat where
  Carrier : Type
  le : Carrier → Carrier → Prop
  bot : Carrier
  sup : (Nat → Carrier) → Carrier
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y
  bot_le : ∀ x, le bot x
  le_sup : ∀ (c : Nat → Carrier) (k : Nat), le (c k) (sup c)
  sup_le : ∀ {c : Nat → Carrier} {u : Carrier}, (∀ k, le (c k) u) → le (sup c) u

/-- Increasing `ω`-chain in an `OmegaLat`. -/
def Chain (A : OmegaLat) (c : Nat → A.Carrier) : Prop :=
  ∀ k, A.le (c k) (c (k + 1))

theorem Chain.le_of_le {A : OmegaLat} {c : Nat → A.Carrier} (hc : Chain A c)
    {i j : Nat} (h : i ≤ j) : A.le (c i) (c j) := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero h
    subst hi; exact A.le_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact A.le_refl _
    · exact A.le_trans (ih (Nat.le_of_lt_succ hlt)) (hc j)

theorem OmegaLat.sup_const (A : OmegaLat) (x : A.Carrier) :
    A.sup (fun _ => x) = x :=
  A.le_antisymm (A.sup_le fun _ => A.le_refl x) (A.le_sup (fun _ => x) 0)

theorem OmegaLat.sup_mono (A : OmegaLat) {c d : Nat → A.Carrier}
    (h : ∀ k, A.le (c k) (d k)) : A.le (A.sup c) (A.sup d) :=
  A.sup_le fun k => A.le_trans (h k) (A.le_sup d k)

theorem OmegaLat.sup_comm (A : OmegaLat) (g : Nat → Nat → A.Carrier) :
    A.sup (fun k => A.sup (fun j => g k j)) = A.sup (fun j => A.sup (fun k => g k j)) := by
  apply A.le_antisymm
  · exact A.sup_le fun k => A.sup_le fun j =>
      A.le_trans (A.le_sup (fun k' => g k' j) k) (A.le_sup (fun j' => A.sup fun k' => g k' j') j)
  · exact A.sup_le fun j => A.sup_le fun k =>
      A.le_trans (A.le_sup (fun j' => g k j') j) (A.le_sup (fun k' => A.sup fun j' => g k' j') k)

theorem OmegaLat.sup_diag (A : OmegaLat) (g : Nat → Nat → A.Carrier)
    (hm₁ : ∀ {i₁ i₂} j, i₁ ≤ i₂ → A.le (g i₁ j) (g i₂ j))
    (hm₂ : ∀ i {j₁ j₂}, j₁ ≤ j₂ → A.le (g i j₁) (g i j₂)) :
    A.sup (fun k => A.sup (fun j => g k j)) = A.sup (fun k => g k k) := by
  apply A.le_antisymm
  · refine A.sup_le fun k => A.sup_le fun j => ?_
    have h1 := hm₁ j (Nat.le_max_left k j)
    have h2 := hm₂ (max k j) (Nat.le_max_right k j)
    exact A.le_trans (A.le_trans h1 h2) (A.le_sup (fun m => g m m) (max k j))
  · exact A.sup_le fun k =>
      A.le_trans (A.le_sup (fun j => g k j) k) (A.le_sup (fun m => A.sup fun j => g m j) k)

/-- Monotone `ω`-chain-continuous maps between `OmegaLat`s. -/
structure Hom (A B : OmegaLat) where
  fn : A.Carrier → B.Carrier
  mono : ∀ {x y}, A.le x y → B.le (fn x) (fn y)
  cont : ∀ c : Nat → A.Carrier, Chain A c → fn (A.sup c) = B.sup (fun k => fn (c k))

theorem Hom.ext {A B : OmegaLat} {f g : Hom A B} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f; cases g; simp only [Hom.mk.injEq]; exact funext h

/-- Pointwise `OmegaLat` structure on `Hom A B`. -/
def homLat (A B : OmegaLat) : OmegaLat where
  Carrier := Hom A B
  le f g := ∀ x, B.le (f.fn x) (g.fn x)
  bot := ⟨fun _ => B.bot, fun _ => B.le_refl B.bot, fun _ _ => (B.sup_const B.bot).symm⟩
  sup c :=
    ⟨fun x => B.sup (fun k => (c k).fn x),
     fun hxy => B.sup_mono fun k => (c k).mono hxy,
     fun d hd => by
       have hstep : (fun k => (c k).fn (A.sup d)) = fun k => B.sup (fun j => (c k).fn (d j)) :=
         funext fun k => (c k).cont d hd
       rw [hstep, B.sup_comm]⟩
  le_refl f x := B.le_refl (f.fn x)
  le_trans h₁ h₂ x := B.le_trans (h₁ x) (h₂ x)
  le_antisymm h₁ h₂ := Hom.ext fun x => B.le_antisymm (h₁ x) (h₂ x)
  bot_le f x := B.bot_le (f.fn x)
  le_sup c k x := B.le_sup (fun j => (c j).fn x) k
  sup_le h x := B.sup_le fun k => h k x

/-- Base lattice `D_0 = Nat → Prop` (sets of naturals under inclusion). -/
def propSeqLat : OmegaLat where
  Carrier := Nat → Prop
  le x y := ∀ i, x i → y i
  bot _ := False
  sup c i := ∃ k, c k i
  le_refl _ _ hx := hx
  le_trans h₁ h₂ i hx := h₂ i (h₁ i hx)
  le_antisymm h₁ h₂ := funext fun i => propext ⟨h₁ i, h₂ i⟩
  bot_le _ _ h := False.elim h
  le_sup _ k _ h := ⟨k, h⟩
  sup_le h i := fun ⟨k, hk⟩ => h k i hk

/-- Finite stages `D_n` of Scott's `D_∞`. -/
def DLat : Nat → OmegaLat
  | 0 => propSeqLat
  | n + 1 => homLat (DLat n) (DLat n)

abbrev D (n : Nat) : Type := (DLat n).Carrier

/-- Stage embeddings `e_n : D_n → D_{n+1}` and projections `p_n : D_{n+1} → D_n`. -/
def ep : (n : Nat) → Hom (DLat n) (DLat (n + 1)) × Hom (DLat (n + 1)) (DLat n)
  | 0 =>
    (⟨fun x => ⟨fun _ => x, fun _ => propSeqLat.le_refl x, fun _ _ => (propSeqLat.sup_const x).symm⟩,
      fun hxy _ => hxy,
      fun _ _ => Hom.ext fun _ => rfl⟩,
     ⟨fun f => f.fn propSeqLat.bot,
      fun hfg => hfg propSeqLat.bot,
      fun _ _ => rfl⟩)
  | n + 1 =>
    let eₙ := (ep n).1
    let pₙ := (ep n).2
    (⟨fun f =>
        ⟨fun y => eₙ.fn (f.fn (pₙ.fn y)),
         fun hxy => eₙ.mono (f.mono (pₙ.mono hxy)),
         fun c hc => by
           rw [pₙ.cont c hc, f.cont (fun k => pₙ.fn (c k)) (fun k => pₙ.mono (hc k)),
               eₙ.cont (fun k => f.fn (pₙ.fn (c k))) (fun k => f.mono (pₙ.mono (hc k)))]⟩,
      fun hfg y => eₙ.mono (hfg (pₙ.fn y)),
      fun c hc => Hom.ext fun y => by
        exact eₙ.cont (fun k => (c k).fn (pₙ.fn y)) (fun k => hc k (pₙ.fn y))⟩,
     ⟨fun g =>
        ⟨fun x => pₙ.fn (g.fn (eₙ.fn x)),
         fun hxy => pₙ.mono (g.mono (eₙ.mono hxy)),
         fun c hc => by
           rw [eₙ.cont c hc, g.cont (fun k => eₙ.fn (c k)) (fun k => eₙ.mono (hc k)),
               pₙ.cont (fun k => g.fn (eₙ.fn (c k))) (fun k => g.mono (eₙ.mono (hc k)))]⟩,
      fun hfg x => pₙ.mono (hfg (eₙ.fn x)),
      fun c hc => Hom.ext fun x => by
        exact pₙ.cont (fun k => (c k).fn (eₙ.fn x)) (fun k => hc k (eₙ.fn x))⟩)

abbrev e (n : Nat) : Hom (DLat n) (DLat (n + 1)) := (ep n).1
abbrev p (n : Nat) : Hom (DLat (n + 1)) (DLat n) := (ep n).2

theorem p_e : ∀ (n : Nat) (x : D n), (p n).fn ((e n).fn x) = x
  | 0, _ => rfl
  | n + 1, f => Hom.ext fun x => by
      change (p n).fn ((e n).fn (f.fn ((p n).fn ((e n).fn x)))) = f.fn x
      rw [p_e n, p_e n]

theorem e_p_le : ∀ (n : Nat) (y : D (n + 1)), (DLat (n + 1)).le ((e n).fn ((p n).fn y)) y
  | 0, f => fun x => f.mono (propSeqLat.bot_le x)
  | n + 1, g => fun y =>
      (DLat (n + 1)).le_trans (e_p_le n (g.fn ((e n).fn ((p n).fn y)))) (g.mono (e_p_le n y))

theorem e_bot : ∀ (n : Nat), (e n).fn (DLat n).bot = (DLat (n + 1)).bot
  | 0 => Hom.ext fun _ => rfl
  | n + 1 => Hom.ext fun _ => e_bot n

theorem p_bot : ∀ (n : Nat), (p n).fn (DLat (n + 1)).bot = (DLat n).bot
  | 0 => rfl
  | n + 1 => Hom.ext fun _ => p_bot n

/-- Identity and composition of continuous `Hom`s, plus conjugation on endomorphisms. -/
def Hom.id (A : OmegaLat) : Hom A A where
  fn x := x
  mono h := h
  cont _ _ := rfl

def Hom.comp {A B C : OmegaLat} (f : Hom B C) (g : Hom A B) : Hom A C where
  fn x := f.fn (g.fn x)
  mono h := f.mono (g.mono h)
  cont c hc := by
    rw [g.cont c hc, f.cont (fun k => g.fn (c k)) (fun k => g.mono (hc k))]

def conjHom {A B : OmegaLat} (f : Hom A B) (g : Hom B A) :
    Hom (homLat A A) (homLat B B) where
  fn h := (f.comp h).comp g
  mono hh y := f.mono (hh (g.fn y))
  cont c hc := Hom.ext fun y => f.cont (fun k => (c k).fn (g.fn y)) (fun k => hc k (g.fn y))

/-- Canonical 100%-computable continuous transition map `shift k m : Hom (DLat k) (DLat m)`,
defined by well-founded recursion on `k + m` without casts (`▸`). -/
def shift : (k m : Nat) → Hom (DLat k) (DLat m)
  | 0, 0 => Hom.id (DLat 0)
  | 0, m + 1 => (e m).comp (shift 0 m)
  | k + 1, 0 => (shift k 0).comp (p k)
  | k + 1, m + 1 => conjHom (shift k m) (shift m k)
termination_by k m => k + m

theorem shift_self : ∀ (k : Nat) (x : D k), (shift k k).fn x = x
  | 0, _ => by rw [shift]; rfl
  | k + 1, f => Hom.ext fun x => by
      rw [shift]
      change (shift k k).fn (f.fn ((shift k k).fn x)) = f.fn x
      rw [shift_self k, shift_self k]

theorem shift_succ_both : ∀ (k m : Nat),
    (k ≤ m → ∀ x : D k, (shift k (m + 1)).fn x = (e m).fn ((shift k m).fn x)) ∧
    (m ≤ k → ∀ x : D (k + 1), (shift (k + 1) m).fn x = (shift k m).fn ((p k).fn x))
  | 0, m =>
    ⟨fun _ _ => by rw [shift]; rfl,
     fun hle x => by
       have hm : m = 0 := Nat.eq_zero_of_le_zero hle
       subst hm
       conv_lhs => rw [shift]
       rfl⟩
  | k + 1, 0 =>
    ⟨fun hle => by omega,
     fun _ _ => by rw [shift]; rfl⟩
  | k + 1, m + 1 =>
    ⟨fun hle f => Hom.ext fun y => by
       have hkm : k ≤ m := Nat.le_of_succ_le_succ hle
       rw [shift, shift]
       change (shift k (m + 1)).fn (f.fn ((shift (m + 1) k).fn y)) =
         (e m).fn ((shift k m).fn (f.fn ((shift m k).fn ((p m).fn y))))
       rw [(shift_succ_both k m).1 hkm, (shift_succ_both m k).2 hkm],
     fun hle f => Hom.ext fun y => by
       have hmk : m ≤ k := Nat.le_of_succ_le_succ hle
       rw [shift, shift]
       change (shift (k + 1) m).fn (f.fn ((shift m (k + 1)).fn y)) =
         (shift k m).fn ((p k).fn (f.fn ((e k).fn ((shift m k).fn y))))
       rw [(shift_succ_both k m).2 hmk, (shift_succ_both m k).1 hmk]⟩
termination_by k m => k + m

theorem shift_succ_right {k m : Nat} (hle : k ≤ m) (x : D k) :
    (shift k (m + 1)).fn x = (e m).fn ((shift k m).fn x) :=
  (shift_succ_both k m).1 hle x

theorem shift_succ_left {k m : Nat} (hle : m ≤ k) (x : D (k + 1)) :
    (shift (k + 1) m).fn x = (shift k m).fn ((p k).fn x) :=
  (shift_succ_both k m).2 hle x

theorem p_shift : ∀ (k m : Nat) (x : D k),
    (p m).fn ((shift k (m + 1)).fn x) = (shift k m).fn x
  | 0, m, x => by
      rw [shift_succ_right (Nat.zero_le m), p_e]
  | k + 1, m, x => by
      by_cases hle : k + 1 ≤ m
      · rw [shift_succ_right hle, p_e]
      · by_cases heq : k = m
        · subst heq
          rw [shift_self (k + 1) x, shift_succ_left (Nat.le_refl k), shift_self k]
        · have hmk : m + 1 ≤ k := by omega
          rw [shift_succ_left hmk, shift_succ_left (Nat.le_of_succ_le hmk)]
          exact p_shift k m ((p k).fn x)

theorem shift_e : ∀ (k m : Nat) (x : D k),
    (shift (k + 1) m).fn ((e k).fn x) = (shift k m).fn x
  | k, 0, x => by
      rw [shift_succ_left (Nat.zero_le k), p_e]
  | k, m + 1, x => by
      by_cases hle : m + 1 ≤ k
      · rw [shift_succ_left hle, p_e]
      · by_cases heq : k = m
        · subst heq
          rw [shift_self (k + 1), shift_succ_right (Nat.le_refl k), shift_self k]
        · have hkm : k + 1 ≤ m := by omega
          rw [shift_succ_right hkm, shift_succ_right (Nat.le_of_succ_le hkm)]
          exact congrArg (e m).fn (shift_e k m x)

theorem shift_bot : ∀ (k m : Nat), (shift k m).fn (DLat k).bot = (DLat m).bot
  | 0, 0 => by rw [shift]; rfl
  | 0, m + 1 => by
      rw [shift]
      change (e m).fn ((shift 0 m).fn (DLat 0).bot) = (DLat (m + 1)).bot
      rw [shift_bot 0 m, e_bot]
  | k + 1, 0 => by
      rw [shift]
      change (shift k 0).fn ((p k).fn (DLat (k + 1)).bot) = (DLat 0).bot
      rw [p_bot, shift_bot k 0]
  | k + 1, m + 1 => Hom.ext fun _ => by
      rw [shift]
      change (shift k m).fn (DLat k).bot = (DLat m).bot
      exact shift_bot k m
termination_by k m => k + m

theorem p_sup_all : ∀ (n : Nat) (c : Nat → D (n + 1)),
    (p n).fn ((DLat (n + 1)).sup c) = (DLat n).sup (fun k => (p n).fn (c k))
  | 0, _ => rfl
  | n + 1, c => Hom.ext fun x => by
      change (p n).fn ((DLat (n + 1)).sup (fun k => (c k).fn ((e n).fn x))) =
        (DLat n).sup (fun k => (p n).fn ((c k).fn ((e n).fn x)))
      exact p_sup_all n (fun k => (c k).fn ((e n).fn x))

theorem e_sup_all : ∀ (n : Nat) (c : Nat → D n),
    (e n).fn ((DLat n).sup c) = (DLat (n + 1)).sup (fun k => (e n).fn (c k))
  | 0, _ => Hom.ext fun _ => rfl
  | n + 1, c => Hom.ext fun y => by
      change (e n).fn ((DLat n).sup (fun k => (c k).fn ((p n).fn y))) =
        (DLat (n + 1)).sup (fun k => (e n).fn ((c k).fn ((p n).fn y)))
      exact e_sup_all n (fun k => (c k).fn ((p n).fn y))

/-- Inverse limit `D_∞`: coherent sequences `(x_n)_n` with `p_n (x_{n+1}) = x_n`. -/
structure DInf where
  at_ : (n : Nat) → D n
  coh : ∀ n, (p n).fn (at_ (n + 1)) = at_ n

theorem DInf.ext {x y : DInf} (h : ∀ n, x.at_ n = y.at_ n) : x = y := by
  cases x; cases y; simp only [DInf.mk.injEq]; exact funext h

/-- `OmegaLat` structure on `D_∞`. -/
def DInfLat : OmegaLat where
  Carrier := DInf
  le x y := ∀ n, (DLat n).le (x.at_ n) (y.at_ n)
  bot := ⟨fun n => (DLat n).bot, fun n => p_bot n⟩
  sup c :=
    ⟨fun n => (DLat n).sup (fun k => (c k).at_ n),
     fun n => by
       rw [p_sup_all]
       have hcongr : (fun k => (p n).fn ((c k).at_ (n + 1))) = fun k => (c k).at_ n :=
         funext fun k => (c k).coh n
       rw [hcongr]⟩
  le_refl x n := (DLat n).le_refl (x.at_ n)
  le_trans h₁ h₂ n := (DLat n).le_trans (h₁ n) (h₂ n)
  le_antisymm h₁ h₂ := DInf.ext fun n => (DLat n).le_antisymm (h₁ n) (h₂ n)
  bot_le x n := (DLat n).bot_le (x.at_ n)
  le_sup c k n := (DLat n).le_sup (fun j => (c j).at_ n) k
  sup_le h n := (DLat n).sup_le fun k => h k n

/-- Canonical embedding `D_k → D_∞`. -/
def embed (k : Nat) : Hom (DLat k) DInfLat where
  fn x := ⟨fun m => (shift k m).fn x, fun m => p_shift k m x⟩
  mono hxy m := (shift k m).mono hxy
  cont c hc := DInf.ext fun m => (shift k m).cont c hc

theorem shift_at_eq_of_le (x : DInf) {k m : Nat} (hle : m ≤ k) :
    (shift k m).fn (x.at_ k) = x.at_ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction r with
  | zero => exact shift_self m (x.at_ m)
  | succ r ih =>
    rw [show m + (r + 1) = (m + r) + 1 by omega,
        shift_succ_left (Nat.le_add_right m r), x.coh (m + r)]
    exact ih

theorem shift_at_le (x : DInf) (k m : Nat) :
    (DLat m).le ((shift k m).fn (x.at_ k)) (x.at_ m) := by
  by_cases hle : m ≤ k
  · rw [shift_at_eq_of_le x hle]
    exact (DLat m).le_refl _
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ m)
    clear hle
    induction r with
    | zero =>
      change (DLat k).le ((shift k k).fn (x.at_ k)) (x.at_ k)
      rw [shift_self k]
      exact (DLat k).le_refl _
    | succ r ih =>
      change (DLat ((k + r) + 1)).le ((shift k ((k + r) + 1)).fn (x.at_ k)) (x.at_ ((k + r) + 1))
      rw [shift_succ_right (Nat.le_add_right k r)]
      exact (DLat ((k + r) + 1)).le_trans
        ((e (k + r)).mono ih)
        (by rw [← x.coh (k + r)]; exact e_p_le (k + r) (x.at_ ((k + r) + 1)))

theorem embed_chain (x : DInf) : Chain DInfLat (fun k => (embed k).fn (x.at_ k)) := by
  intro k m
  change (DLat m).le ((shift k m).fn (x.at_ k)) ((shift (k + 1) m).fn (x.at_ (k + 1)))
  rw [← shift_e k m (x.at_ k), ← x.coh k]
  exact (shift (k + 1) m).mono (e_p_le k (x.at_ (k + 1)))

theorem sup_embed_eq (x : DInf) :
    DInfLat.sup (fun k => (embed k).fn (x.at_ k)) = x := by
  apply DInfLat.le_antisymm
  · exact DInfLat.sup_le fun k m => shift_at_le x k m
  · intro m
    have hle := DInfLat.le_sup (fun k => (embed k).fn (x.at_ k)) m m
    simpa [embed, shift_self] using hle

/-- Application in `D_∞`: `appInf x y = ⨆_k embed_k ((x_{k+1}) (y_k))`. -/
def appInf (x y : DInf) : DInf where
  at_ m := (DLat m).sup (fun k => (shift k m).fn ((x.at_ (k + 1)).fn (y.at_ k)))
  coh m := by
    rw [p_sup_all]
    congr 1
    funext k
    exact p_shift k m _

theorem appInf_mono {x₁ x₂ y₁ y₂ : DInf} (hx : DInfLat.le x₁ x₂) (hy : DInfLat.le y₁ y₂) :
    DInfLat.le (appInf x₁ y₁) (appInf x₂ y₂) := by
  intro m
  refine (DLat m).sup_mono fun k => (shift k m).mono ?_
  exact (DLat k).le_trans (hx (k + 1) (y₁.at_ k)) ((x₂.at_ (k + 1)).mono (hy k))

theorem appInf_cont_joint (c d : Nat → DInf) (hc : Chain DInfLat c) (hd : Chain DInfLat d) :
    appInf (DInfLat.sup c) (DInfLat.sup d) = DInfLat.sup (fun i => appInf (c i) (d i)) := by
  apply DInf.ext
  intro m
  change (DLat m).sup (fun k => (shift k m).fn
      ((DLat k).sup (fun i => ((c i).at_ (k + 1)).fn ((DLat k).sup (fun j => (d j).at_ k))))) =
    (DLat m).sup (fun i => (DLat m).sup (fun k =>
      (shift k m).fn (((c i).at_ (k + 1)).fn ((d i).at_ k))))
  have hinner : ∀ k,
      (DLat k).sup (fun i => ((c i).at_ (k + 1)).fn ((DLat k).sup (fun j => (d j).at_ k))) =
      (DLat k).sup (fun i => ((c i).at_ (k + 1)).fn ((d i).at_ k)) := by
    intro k
    have hcont : ∀ i, ((c i).at_ (k + 1)).fn ((DLat k).sup (fun j => (d j).at_ k)) =
        (DLat k).sup (fun j => ((c i).at_ (k + 1)).fn ((d j).at_ k)) :=
      fun i => ((c i).at_ (k + 1)).cont (fun j => (d j).at_ k) (fun j => hd j k)
    simp only [hcont]
    exact (DLat k).sup_diag (fun i j => ((c i).at_ (k + 1)).fn ((d j).at_ k))
      (fun j hle => hc.le_of_le hle (k + 1) ((d j).at_ k))
      (fun i _ _ hle => ((c i).at_ (k + 1)).mono (hd.le_of_le hle k))
  simp only [hinner]
  have hshift : ∀ k,
      (shift k m).fn ((DLat k).sup (fun i => ((c i).at_ (k + 1)).fn ((d i).at_ k))) =
      (DLat m).sup (fun i => (shift k m).fn (((c i).at_ (k + 1)).fn ((d i).at_ k))) := by
    intro k
    apply (shift k m).cont
    intro i
    exact (DLat k).le_trans (hc i (k + 1) ((d i).at_ k))
      (((c (i + 1)).at_ (k + 1)).mono (hd i k))
  simp only [hshift]
  exact (DLat m).sup_comm _

/-- Abstraction in `D_∞`: `(lamInf f)_{n+1} a = (f (embed_n a))_n`. -/
def lamInf (f : Hom DInfLat DInfLat) : DInf where
  at_
    | 0 => (p 0).fn
        ⟨fun a => (f.fn ((embed 0).fn a)).at_ 0,
         fun hxy => f.mono ((embed 0).mono hxy) 0,
         fun c hc => by
           have h : f.fn ((embed 0).fn ((DLat 0).sup c)) =
               DInfLat.sup (fun k => f.fn ((embed 0).fn (c k))) := by
             rw [(embed 0).cont c hc,
                 f.cont (fun k => (embed 0).fn (c k)) (fun k => (embed 0).mono (hc k))]
           exact congrArg (fun z : DInf => z.at_ 0) h⟩
    | n + 1 =>
        ⟨fun a => (f.fn ((embed n).fn a)).at_ n,
         fun hxy => f.mono ((embed n).mono hxy) n,
         fun c hc => by
           have h : f.fn ((embed n).fn ((DLat n).sup c)) =
               DInfLat.sup (fun k => f.fn ((embed n).fn (c k))) := by
             rw [(embed n).cont c hc,
                 f.cont (fun k => (embed n).fn (c k)) (fun k => (embed n).mono (hc k))]
           exact congrArg (fun z : DInf => z.at_ n) h⟩
  coh
    | 0 => rfl
    | n + 1 => Hom.ext fun a => by
        change (p n).fn ((f.fn ((embed (n + 1)).fn ((e n).fn a))).at_ (n + 1)) =
          (f.fn ((embed n).fn a)).at_ n
        have heq : (embed (n + 1)).fn ((e n).fn a) = (embed n).fn a :=
          DInf.ext fun m => shift_e n m a
        rw [heq, (f.fn ((embed n).fn a)).coh n]

/-- **Exact `β` in `D_∞`:** `appInf (lamInf f) y = f y`. -/
theorem appInf_lamInf (f : Hom DInfLat DInfLat) (y : DInf) :
    appInf (lamInf f) y = f.fn y := by
  have hsup : f.fn y = DInfLat.sup (fun k => f.fn ((embed k).fn (y.at_ k))) := by
    conv_lhs => rw [← sup_embed_eq y]
    exact f.cont (fun k => (embed k).fn (y.at_ k)) (embed_chain y)
  rw [hsup]
  apply DInf.ext
  intro m
  apply (DLat m).le_antisymm
  · refine (DLat m).sup_le fun k => ?_
    change (DLat m).le ((shift k m).fn ((f.fn ((embed k).fn (y.at_ k))).at_ k)) _
    exact (DLat m).le_trans
      (shift_at_le (f.fn ((embed k).fn (y.at_ k))) k m)
      ((DLat m).le_sup (fun j => (f.fn ((embed j).fn (y.at_ j))).at_ m) k)
  · refine (DLat m).sup_le fun j => ?_
    let k := max j m
    have hjk : j ≤ k := Nat.le_max_left j m
    have hmk : m ≤ k := Nat.le_max_right j m
    have hchain : DInfLat.le (f.fn ((embed j).fn (y.at_ j))) (f.fn ((embed k).fn (y.at_ k))) :=
      f.mono ((embed_chain y).le_of_le hjk)
    have h1 : (DLat m).le ((f.fn ((embed j).fn (y.at_ j))).at_ m)
        ((f.fn ((embed k).fn (y.at_ k))).at_ m) := hchain m
    have h2 : (shift k m).fn ((f.fn ((embed k).fn (y.at_ k))).at_ k) =
        (f.fn ((embed k).fn (y.at_ k))).at_ m :=
      shift_at_eq_of_le (f.fn ((embed k).fn (y.at_ k))) hmk
    exact (DLat m).le_trans h1
      (by rw [← h2]; exact (DLat m).le_sup (fun i => (shift i m).fn (((lamInf f).at_ (i + 1)).fn (y.at_ i))) k)

/-- **Exact `λ`-`η` in `D_∞`:** `lamInf (appInf x) = x`. -/
theorem lamInf_appInf (x : DInf) (hcont : Hom DInfLat DInfLat)
    (hfn : ∀ y, hcont.fn y = appInf x y) :
    lamInf hcont = x := by
  have hsucc : ∀ m, (lamInf hcont).at_ (m + 1) = x.at_ (m + 1) := by
    intro m
    apply Hom.ext
    intro a
    change (hcont.fn ((embed m).fn a)).at_ m = (x.at_ (m + 1)).fn a
    rw [hfn]
    change (DLat m).sup (fun k => (shift k m).fn ((x.at_ (k + 1)).fn ((shift m k).fn a))) =
      (x.at_ (m + 1)).fn a
    have hstep_eq : ∀ r,
        (shift (m + r) m).fn ((x.at_ (m + r + 1)).fn ((shift m (m + r)).fn a)) =
          (x.at_ (m + 1)).fn a := by
      intro r
      induction r with
      | zero => simp [shift_self]
      | succ r ih =>
        rw [show m + (r + 1) = (m + r) + 1 by omega,
            shift_succ_left (Nat.le_add_right m r),
            shift_succ_right (Nat.le_add_right m r)]
        change (shift (m + r) m).fn (((p (m + r + 1)).fn (x.at_ (m + r + 2))).fn ((shift m (m + r)).fn a)) = _
        rw [x.coh (m + r + 1)]
        exact ih
    have hchain_term : Chain (DLat m)
        (fun k => (shift k m).fn ((x.at_ (k + 1)).fn ((shift m k).fn a))) := by
      intro k
      change (DLat m).le ((shift k m).fn ((x.at_ (k + 1)).fn ((shift m k).fn a)))
        ((shift (k + 1) m).fn ((x.at_ (k + 2)).fn ((shift m (k + 1)).fn a)))
      rw [← shift_e k m ((x.at_ (k + 1)).fn ((shift m k).fn a))]
      refine (shift (k + 1) m).mono ?_
      have h1 : (DLat (k + 1)).le
          ((e k).fn ((x.at_ (k + 1)).fn ((shift m k).fn a)))
          ((x.at_ (k + 2)).fn ((e k).fn ((shift m k).fn a))) := by
        rw [← x.coh (k + 1)]
        exact e_p_le k ((x.at_ (k + 2)).fn ((e k).fn ((shift m k).fn a)))
      have h2 : (DLat (k + 1)).le ((e k).fn ((shift m k).fn a)) ((shift m (k + 1)).fn a) := by
        by_cases hle : m ≤ k
        · rw [shift_succ_right hle]; exact (DLat (k + 1)).le_refl _
        · rw [← p_shift m k a]
          exact e_p_le k ((shift m (k + 1)).fn a)
      exact (DLat (k + 1)).le_trans h1 ((x.at_ (k + 2)).mono h2)
    apply (DLat m).le_antisymm
    · refine (DLat m).sup_le fun k => ?_
      by_cases hle : m ≤ k
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle
        rw [hstep_eq r]; exact (DLat m).le_refl _
      · have hle_m := hchain_term.le_of_le (by omega : k ≤ m)
        have hm0 := hstep_eq 0
        simp only [Nat.add_zero] at hm0
        rw [hm0] at hle_m
        exact hle_m
    · have hm0 := hstep_eq 0
      simp only [Nat.add_zero] at hm0
      rw [← hm0]
      exact (DLat m).le_sup (fun k => (shift k m).fn ((x.at_ (k + 1)).fn ((shift m k).fn a))) m
  apply DInf.ext
  intro n
  cases n with
  | zero =>
    rw [← (lamInf hcont).coh 0, hsucc 0, x.coh 0]
  | succ m => exact hsucc m

theorem lamInf_mono {f g : Hom DInfLat DInfLat} (h : ∀ x, DInfLat.le (f.fn x) (g.fn x)) :
    DInfLat.le (lamInf f) (lamInf g) := by
  intro n
  cases n with
  | zero => exact h ((embed 0).fn propSeqLat.bot) 0
  | succ m => intro a; exact h ((embed m).fn a) m

theorem lamInf_sup (c : Nat → Hom DInfLat DInfLat) :
    lamInf ((homLat DInfLat DInfLat).sup c) = DInfLat.sup (fun k => lamInf (c k)) := by
  apply DInf.ext
  intro n
  cases n with
  | zero => rfl
  | succ m =>
    apply Hom.ext; intro a; rfl

/-- Exact pairing algebra `A × A ≅ A` on an `OmegaLat`. -/
structure PairAlg (A : OmegaLat) where
  pr : A.Carrier → A.Carrier → A.Carrier
  fs : A.Carrier → A.Carrier
  sn : A.Carrier → A.Carrier
  pr_mono : ∀ {a₁ a₂ b₁ b₂}, A.le a₁ a₂ → A.le b₁ b₂ → A.le (pr a₁ b₁) (pr a₂ b₂)
  pr_sup : ∀ (c d : Nat → A.Carrier), Chain A c → Chain A d →
    pr (A.sup c) (A.sup d) = A.sup (fun k => pr (c k) (d k))
  fs_mono : ∀ {x y}, A.le x y → A.le (fs x) (fs y)
  fs_sup : ∀ (c : Nat → A.Carrier), fs (A.sup c) = A.sup (fun k => fs (c k))
  sn_mono : ∀ {x y}, A.le x y → A.le (sn x) (sn y)
  sn_sup : ∀ (c : Nat → A.Carrier), sn (A.sup c) = A.sup (fun k => sn (c k))
  fs_pr : ∀ a b, fs (pr a b) = a
  sn_pr : ∀ a b, sn (pr a b) = b
  pr_fs_sn : ∀ x, pr (fs x) (sn x) = x

/-- Base pairing algebra on `D_0 = Nat → Prop` via even/odd interleaving. -/
def pairAlg0 : PairAlg propSeqLat where
  pr a b i := if i % 2 = 0 then a (i / 2) else b (i / 2)
  fs x i := x (2 * i)
  sn x i := x (2 * i + 1)
  pr_mono ha hb i h := by
    dsimp only at h ⊢
    split at h <;> split <;> first | exact ha _ h | exact hb _ h | contradiction
  pr_sup c d _ _ := by
    funext i
    apply propext
    by_cases h : i % 2 = 0 <;> simp [propSeqLat, h]
  fs_mono h i hx := h (2 * i) hx
  fs_sup _ := rfl
  sn_mono h i hx := h (2 * i + 1) hx
  sn_sup _ := rfl
  fs_pr a b := funext fun i => by simp [Nat.mul_mod_right, Nat.mul_div_right]
  sn_pr a b := funext fun i => by
    have hdiv : (2 * i + 1) / 2 = i := by omega
    simp [hdiv]
  pr_fs_sn x := funext fun i => by
    by_cases h : i % 2 = 0
    · have hmul : 2 * (i / 2) = i := by omega
      simp [h, hmul]
    · have hmul : 2 * (i / 2) + 1 = i := by omega
      simp [h, hmul]

/-- Lift a `PairAlg` from `B` to `homLat A B` pointwise. -/
def pairAlgHom (A B : OmegaLat) (P : PairAlg B) : PairAlg (homLat A B) where
  pr f g :=
    ⟨fun x => P.pr (f.fn x) (g.fn x),
     fun hxy => P.pr_mono (f.mono hxy) (g.mono hxy),
     fun c hc => by
       rw [f.cont c hc, g.cont c hc,
           P.pr_sup (fun k => f.fn (c k)) (fun k => g.fn (c k))
             (fun k => f.mono (hc k)) (fun k => g.mono (hc k))]⟩
  fs h :=
    ⟨fun x => P.fs (h.fn x),
     fun hxy => P.fs_mono (h.mono hxy),
     fun c hc => by rw [h.cont c hc, P.fs_sup]⟩
  sn h :=
    ⟨fun x => P.sn (h.fn x),
     fun hxy => P.sn_mono (h.mono hxy),
     fun c hc => by rw [h.cont c hc, P.sn_sup]⟩
  pr_mono hf hg x := P.pr_mono (hf x) (hg x)
  pr_sup c d hc hd := Hom.ext fun x =>
    P.pr_sup (fun k => (c k).fn x) (fun k => (d k).fn x) (fun k => hc k x) (fun k => hd k x)
  fs_mono h x := P.fs_mono (h x)
  fs_sup c := Hom.ext fun x => P.fs_sup (fun k => (c k).fn x)
  sn_mono h x := P.sn_mono (h x)
  sn_sup c := Hom.ext fun x => P.sn_sup (fun k => (c k).fn x)
  fs_pr f g := Hom.ext fun x => P.fs_pr (f.fn x) (g.fn x)
  sn_pr f g := Hom.ext fun x => P.sn_pr (f.fn x) (g.fn x)
  pr_fs_sn h := Hom.ext fun x => P.pr_fs_sn (h.fn x)

/-- Stage-wise exact pairing algebras `D_n × D_n ≅ D_n`. -/
def pairAlg : (n : Nat) → PairAlg (DLat n)
  | 0 => pairAlg0
  | n + 1 => pairAlgHom (DLat n) (DLat n) (pairAlg n)

theorem p_pairAlg_pr : ∀ (n : Nat) (a b : D (n + 1)),
    (p n).fn ((pairAlg (n + 1)).pr a b) = (pairAlg n).pr ((p n).fn a) ((p n).fn b)
  | 0, _, _ => rfl
  | n + 1, f, g => Hom.ext fun x => by
      change (p n).fn ((pairAlg (n + 1)).pr (f.fn ((e n).fn x)) (g.fn ((e n).fn x))) =
        (pairAlg n).pr ((p n).fn (f.fn ((e n).fn x))) ((p n).fn (g.fn ((e n).fn x)))
      exact p_pairAlg_pr n _ _

theorem p_pairAlg_fs : ∀ (n : Nat) (x : D (n + 1)),
    (p n).fn ((pairAlg (n + 1)).fs x) = (pairAlg n).fs ((p n).fn x)
  | 0, _ => rfl
  | n + 1, f => Hom.ext fun x => p_pairAlg_fs n (f.fn ((e n).fn x))

theorem p_pairAlg_sn : ∀ (n : Nat) (x : D (n + 1)),
    (p n).fn ((pairAlg (n + 1)).sn x) = (pairAlg n).sn ((p n).fn x)
  | 0, _ => rfl
  | n + 1, f => Hom.ext fun x => p_pairAlg_sn n (f.fn ((e n).fn x))

/-- Exact pairing algebra `D_∞ × D_∞ ≅ D_∞`. -/
def pairInf (x y : DInf) : DInf where
  at_ n := (pairAlg n).pr (x.at_ n) (y.at_ n)
  coh n := by rw [p_pairAlg_pr, x.coh, y.coh]

def fstInf (x : DInf) : DInf where
  at_ n := (pairAlg n).fs (x.at_ n)
  coh n := by rw [p_pairAlg_fs, x.coh]

def sndInf (x : DInf) : DInf where
  at_ n := (pairAlg n).sn (x.at_ n)
  coh n := by rw [p_pairAlg_sn, x.coh]

theorem fstInf_pairInf (x y : DInf) : fstInf (pairInf x y) = x :=
  DInf.ext fun n => (pairAlg n).fs_pr (x.at_ n) (y.at_ n)

theorem sndInf_pairInf (x y : DInf) : sndInf (pairInf x y) = y :=
  DInf.ext fun n => (pairAlg n).sn_pr (x.at_ n) (y.at_ n)

theorem pairInf_fst_snd (x : DInf) : pairInf (fstInf x) (sndInf x) = x :=
  DInf.ext fun n => (pairAlg n).pr_fs_sn (x.at_ n)

theorem pairInf_mono {x₁ x₂ y₁ y₂ : DInf} (hx : DInfLat.le x₁ x₂) (hy : DInfLat.le y₁ y₂) :
    DInfLat.le (pairInf x₁ y₁) (pairInf x₂ y₂) :=
  fun n => (pairAlg n).pr_mono (hx n) (hy n)

theorem pairInf_cont (c d : Nat → DInf) (hc : Chain DInfLat c) (hd : Chain DInfLat d) :
    pairInf (DInfLat.sup c) (DInfLat.sup d) = DInfLat.sup (fun k => pairInf (c k) (d k)) :=
  DInf.ext fun n => (pairAlg n).pr_sup (fun k => (c k).at_ n) (fun k => (d k).at_ n)
    (fun k => hc k n) (fun k => hd k n)

theorem fstInf_mono {x y : DInf} (h : DInfLat.le x y) : DInfLat.le (fstInf x) (fstInf y) :=
  fun n => (pairAlg n).fs_mono (h n)

theorem fstInf_cont (c : Nat → DInf) :
    fstInf (DInfLat.sup c) = DInfLat.sup (fun k => fstInf (c k)) :=
  DInf.ext fun n => (pairAlg n).fs_sup (fun k => (c k).at_ n)

theorem sndInf_mono {x y : DInf} (h : DInfLat.le x y) : DInfLat.le (sndInf x) (sndInf y) :=
  fun n => (pairAlg n).sn_mono (h n)

theorem sndInf_cont (c : Nat → DInf) :
    sndInf (DInfLat.sup c) = DInfLat.sup (fun k => sndInf (c k)) :=
  DInf.ext fun n => (pairAlg n).sn_sup (fun k => (c k).at_ n)

/-- Distinct semantic values for literals `lit n` (`embed 0 {n}`). -/
def litSem (n : Nat) : DInf := (embed 0).fn (show D 0 from fun i => i = n)

theorem litSem_at0 (n i : Nat) : (litSem n).at_ 0 i = (i = n) := by
  change ((shift 0 0).fn (show D 0 from fun j => j = n)) i = (i = n)
  rw [shift_self 0]

theorem litSem_ne {m n : Nat} (hne : m ≠ n) : litSem m ≠ litSem n := by
  intro heq
  have h0 : (litSem m).at_ 0 m = (litSem n).at_ 0 m := by rw [heq]
  rw [litSem_at0, litSem_at0] at h0
  exact hne (h0.mp rfl)

theorem litSem_ne_bot (n : Nat) : litSem n ≠ DInfLat.bot := by
  intro heq
  have h0 : (litSem n).at_ 0 n = DInfLat.bot.at_ 0 n := by rw [heq]
  rw [litSem_at0] at h0
  exact h0.mp rfl

/-- `OmegaLat` of de Bruijn value environments `Nat → D_∞`. -/
def EnvLat : OmegaLat where
  Carrier := Nat → DInf
  le ρ₁ ρ₂ := ∀ i, DInfLat.le (ρ₁ i) (ρ₂ i)
  bot _ := DInfLat.bot
  sup c i := DInfLat.sup (fun k => c k i)
  le_refl ρ i := DInfLat.le_refl (ρ i)
  le_trans h₁ h₂ i := DInfLat.le_trans (h₁ i) (h₂ i)
  le_antisymm h₁ h₂ := funext fun i => DInfLat.le_antisymm (h₁ i) (h₂ i)
  bot_le ρ i := DInfLat.bot_le (ρ i)
  le_sup c k i := DInfLat.le_sup (fun j => c j i) k
  sup_le h i := DInfLat.sup_le fun k => h k i

/-- Prepend a value `v` to a de Bruijn environment `ρ`. -/
def consEnv (v : DInf) (ρ : Nat → DInf) : Nat → DInf
  | 0 => v
  | i + 1 => ρ i

theorem consEnv_mono {v₁ v₂ : DInf} {ρ₁ ρ₂ : Nat → DInf}
    (hv : DInfLat.le v₁ v₂) (hρ : EnvLat.le ρ₁ ρ₂) :
    EnvLat.le (consEnv v₁ ρ₁) (consEnv v₂ ρ₂)
  | 0 => hv
  | i + 1 => hρ i

theorem consEnv_sup (v : Nat → DInf) (ρ : Nat → Nat → DInf) :
    consEnv (DInfLat.sup v) (EnvLat.sup ρ) = EnvLat.sup (fun k => consEnv (v k) (ρ k)) := by
  funext i
  cases i <;> rfl

/-- Semantic values of constants in `sampleConvEnv`. -/
def idSem : DInf :=
  lamInf ⟨id, fun h => h, fun _ _ => rfl⟩

def constZeroSem : DInf :=
  lamInf ⟨fun _ => litSem 0, fun _ => DInfLat.le_refl _, fun _ _ => (DInfLat.sup_const _).symm⟩

def evalConst : Nat → DInf
  | 0 => DInfLat.bot
  | 1 => idSem
  | 2 => idSem
  | 3 => constZeroSem
  | _ => DInfLat.bot

/-- Continuous denotational semantics of `ConvTerm` in Scott's `D_∞`. -/
def evalHom : ConvTerm → Hom EnvLat DInfLat
  | .var i =>
    ⟨fun ρ => ρ i, fun h => h i, fun _ _ => rfl⟩
  | .const id =>
    ⟨fun _ => evalConst id,
     fun _ => DInfLat.le_refl _,
     fun _ _ => (DInfLat.sup_const _).symm⟩
  | .lit n =>
    ⟨fun _ => litSem n,
     fun _ => DInfLat.le_refl _,
     fun _ _ => (DInfLat.sup_const _).symm⟩
  | .app f a =>
    let hf := evalHom f; let ha := evalHom a
    ⟨fun ρ => appInf (hf.fn ρ) (ha.fn ρ),
     fun h => appInf_mono (hf.mono h) (ha.mono h),
     fun c hc => by
       rw [hf.cont c hc, ha.cont c hc,
           appInf_cont_joint _ _ (fun k => hf.mono (hc k)) (fun k => ha.mono (hc k))]⟩
  | .lam body =>
    let hb := evalHom body
    let bodyHom (ρ : Nat → DInf) : Hom DInfLat DInfLat :=
      ⟨fun v => hb.fn (consEnv v ρ),
       fun hv => hb.mono (consEnv_mono hv (EnvLat.le_refl ρ)),
       fun c hc => by
         have hcons : consEnv (DInfLat.sup c) ρ = EnvLat.sup (fun k => consEnv (c k) ρ) := by
           funext i
           cases i with
           | zero => rfl
           | succ j => exact (DInfLat.sup_const (ρ j)).symm
         rw [hcons]
         exact hb.cont (fun k => consEnv (c k) ρ) (fun k => consEnv_mono (hc k) (EnvLat.le_refl ρ))⟩
    ⟨fun ρ => lamInf (bodyHom ρ),
     fun hρ => lamInf_mono fun v => hb.mono (consEnv_mono (DInfLat.le_refl v) hρ),
     fun c hc => by
       rw [← lamInf_sup (fun k => bodyHom (c k))]
       congr 1
       apply Hom.ext; intro v
       have hcons : consEnv v (EnvLat.sup c) = EnvLat.sup (fun k => consEnv v (c k)) := by
         funext i
         cases i with
         | zero => exact (DInfLat.sup_const v).symm
         | succ j => rfl
       change hb.fn (consEnv v (EnvLat.sup c)) = DInfLat.sup (fun k => hb.fn (consEnv v (c k)))
       rw [hcons]
       exact hb.cont (fun k => consEnv v (c k)) (fun k => consEnv_mono (DInfLat.le_refl v) (hc k))⟩
  | .letE val body =>
    let hv := evalHom val; let hb := evalHom body
    ⟨fun ρ => hb.fn (consEnv (hv.fn ρ) ρ),
     fun h => hb.mono (consEnv_mono (hv.mono h) h),
     fun c hc => by
       have hstep : consEnv (hv.fn (EnvLat.sup c)) (EnvLat.sup c) =
           EnvLat.sup (fun k => consEnv (hv.fn (c k)) (c k)) := by
         rw [hv.cont c hc]
         exact consEnv_sup (fun k => hv.fn (c k)) c
       change hb.fn (consEnv (hv.fn (EnvLat.sup c)) (EnvLat.sup c)) = _
       rw [hstep]
       exact hb.cont (fun k => consEnv (hv.fn (c k)) (c k))
         (fun k => consEnv_mono (hv.mono (hc k)) (hc k))⟩
  | .mkPair a b =>
    let ha := evalHom a; let hb := evalHom b
    ⟨fun ρ => pairInf (ha.fn ρ) (hb.fn ρ),
     fun h => pairInf_mono (ha.mono h) (hb.mono h),
     fun c hc => by
       change pairInf (ha.fn (EnvLat.sup c)) (hb.fn (EnvLat.sup c)) = _
       rw [ha.cont c hc, hb.cont c hc]
       exact pairInf_cont (fun k => ha.fn (c k)) (fun k => hb.fn (c k))
         (fun k => ha.mono (hc k)) (fun k => hb.mono (hc k))⟩
  | .fst s =>
    let hs := evalHom s
    ⟨fun ρ => fstInf (hs.fn ρ),
     fun h => fstInf_mono (hs.mono h),
     fun c hc => by
       change fstInf (hs.fn (EnvLat.sup c)) = _
       rw [hs.cont c hc]
       exact fstInf_cont (fun k => hs.fn (c k))⟩
  | .snd s =>
    let hs := evalHom s
    ⟨fun ρ => sndInf (hs.fn ρ),
     fun h => sndInf_mono (hs.mono h),
     fun c hc => by
       change sndInf (hs.fn (EnvLat.sup c)) = _
       rw [hs.cont c hc]
       exact sndInf_cont (fun k => hs.fn (c k))⟩

abbrev eval (ρ : Nat → DInf) (t : ConvTerm) : DInf := (evalHom t).fn ρ

theorem eval_congr {ρ₁ ρ₂ : Nat → DInf} (h : ∀ i, ρ₁ i = ρ₂ i) (t : ConvTerm) :
    eval ρ₁ t = eval ρ₂ t := by
  have heq : ρ₁ = ρ₂ := funext h
  rw [heq]

theorem eval_lift_gen (t : ConvTerm) (c n : Nat) (ρ₁ ρ₂ : Nat → DInf)
    (h : ∀ i, ρ₁ (if i < c then i else i + n) = ρ₂ i) :
    eval ρ₁ (convLift c n t) = eval ρ₂ t := by
  induction t generalizing c ρ₁ ρ₂ with
  | var i => exact h i
  | const _ | lit _ => rfl
  | app f a ihf iha =>
    exact congrArg₂ appInf (ihf c ρ₁ ρ₂ h) (iha c ρ₁ ρ₂ h)
  | mkPair a b iha ihb =>
    exact congrArg₂ pairInf (iha c ρ₁ ρ₂ h) (ihb c ρ₁ ρ₂ h)
  | fst s ih => exact congrArg fstInf (ih c ρ₁ ρ₂ h)
  | snd s ih => exact congrArg sndInf (ih c ρ₁ ρ₂ h)
  | lam b ih =>
    change lamInf _ = lamInf _
    congr 1
    apply Hom.ext; intro v
    apply ih (c + 1) (consEnv v ρ₁) (consEnv v ρ₂)
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      by_cases hj : j < c
      · have hj' : j + 1 < c + 1 := by omega
        simp only [hj', ↓reduceIte, consEnv]
        simpa [hj] using h j
      · have hj' : ¬ j + 1 < c + 1 := by omega
        simp only [hj', ↓reduceIte, show j + 1 + n = (j + n) + 1 by omega, consEnv]
        simpa [hj] using h j
  | letE v b ihv ihb =>
    change eval (consEnv (eval ρ₁ (convLift c n v)) ρ₁) (convLift (c + 1) n b) =
      eval (consEnv (eval ρ₂ v) ρ₂) b
    rw [ihv c ρ₁ ρ₂ h]
    apply ihb (c + 1)
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      by_cases hj : j < c
      · have hj' : j + 1 < c + 1 := by omega
        simp only [hj', ↓reduceIte, consEnv]
        simpa [hj] using h j
      · have hj' : ¬ j + 1 < c + 1 := by omega
        simp only [hj', ↓reduceIte, show j + 1 + n = (j + n) + 1 by omega, consEnv]
        simpa [hj] using h j

theorem eval_lift01 (v : DInf) (ρ : Nat → DInf) (t : ConvTerm) :
    eval (consEnv v ρ) (convLift 0 1 t) = eval ρ t :=
  eval_lift_gen t 0 1 (consEnv v ρ) ρ (fun _ => rfl)

theorem eval_subst (t : ConvTerm) (σ : Nat → ConvTerm) (ρ : Nat → DInf) :
    eval ρ (convSubst σ t) = eval (fun i => eval ρ (σ i)) t := by
  induction t generalizing σ ρ with
  | var _ | const _ | lit _ => rfl
  | app f a ihf iha => exact congrArg₂ appInf (ihf σ ρ) (iha σ ρ)
  | mkPair a b iha ihb => exact congrArg₂ pairInf (iha σ ρ) (ihb σ ρ)
  | fst s ih => exact congrArg fstInf (ih σ ρ)
  | snd s ih => exact congrArg sndInf (ih σ ρ)
  | lam b ih =>
    change lamInf _ = lamInf _
    congr 1
    apply Hom.ext; intro v
    change eval (consEnv v ρ) (convSubst (upN convLift ConvTerm.var 1 σ) b) =
      eval (consEnv v (fun i => eval ρ (σ i))) b
    rw [ih (upN convLift ConvTerm.var 1 σ) (consEnv v ρ)]
    apply eval_congr
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      simp only [upN, Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le j)), ↓reduceIte,
        Nat.add_sub_cancel, consEnv]
      exact eval_lift01 v ρ (σ j)
  | letE val b ihv ihb =>
    change eval (consEnv (eval ρ (convSubst σ val)) ρ) (convSubst (upN convLift ConvTerm.var 1 σ) b) =
      eval (consEnv (eval (fun i => eval ρ (σ i)) val) (fun i => eval ρ (σ i))) b
    rw [ihv σ ρ, ihb (upN convLift ConvTerm.var 1 σ)]
    apply eval_congr
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      simp only [upN, Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le j)), ↓reduceIte,
        Nat.add_sub_cancel, consEnv]
      exact eval_lift01 _ ρ (σ j)

theorem eval_inst0 (body arg : ConvTerm) (ρ : Nat → DInf) :
    eval ρ (convSyntax.inst0 body arg) = eval (consEnv (eval ρ arg) ρ) body := by
  rw [BindingSyntax.inst0]
  change eval ρ (convSubst (convSyntax.singleSubst arg) body) = _
  rw [eval_subst]
  apply eval_congr
  intro i
  cases i <;> rfl

/-- Self-application combinator `ω = ⟦λ x. x x⟧` in `D_∞`. -/
def omegaHalfSem : DInf :=
  eval (fun _ => DInfLat.bot) (.lam (.app (.var 0) (.var 0)))

private theorem shift_app_self (k : Nat) (f : D (k + 1)) : ∀ r : Nat,
    ((shift (k + 1) (k + 1 + r + 1)).fn f).fn ((shift (k + 1) (k + 1 + r)).fn f) =
      (shift k (k + 1 + r)).fn (f.fn ((p k).fn f))
  | 0 => by
    change ((shift (k + 1) (k + 2)).fn f).fn ((shift (k + 1) (k + 1)).fn f) =
      (shift k (k + 1)).fn (f.fn ((p k).fn f))
    rw [shift_self (k + 1) f, shift_succ_right (Nat.le_refl (k + 1)) f,
        shift_self (k + 1) f, shift_succ_right (Nat.le_refl k), shift_self k]
    rfl
  | r + 1 => by
    let n := k + 1 + r
    have h1 : k + 1 ≤ n + 1 := by omega
    have h2 : k + 1 ≤ n := by omega
    have h3 : k ≤ n := by omega
    change ((shift (k + 1) ((n + 1) + 1)).fn f).fn ((shift (k + 1) (n + 1)).fn f) =
      (shift k (n + 1)).fn (f.fn ((p k).fn f))
    rw [shift_succ_right h1 f]
    conv_lhs => arg 2; rw [shift_succ_right h2 f]
    change (e n).fn (((shift (k + 1) (n + 1)).fn f).fn
        ((p n).fn ((e n).fn ((shift (k + 1) n).fn f)))) = _
    rw [p_e n, shift_app_self k f r, ← shift_succ_right h3]

private theorem omegaHalfSem_app_bot : ∀ k : Nat,
    (omegaHalfSem.at_ (k + 1)).fn (omegaHalfSem.at_ k) = (DLat k).bot := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hbot_emb : (embed 0).fn (DLat 0).bot = DInfLat.bot :=
      DInf.ext fun m => shift_bot 0 m
    have happ_bot : appInf DInfLat.bot DInfLat.bot = DInfLat.bot := by
      apply DInf.ext; intro m
      change (DLat m).sup (fun j => (shift j m).fn ((DLat j).bot)) = (DLat m).bot
      have hconst : (fun j => (shift j m).fn (DLat j).bot) = fun _ => (DLat m).bot :=
        funext fun j => shift_bot j m
      rw [hconst, (DLat m).sup_const]
    cases k with
    | zero =>
      have h0 : omegaHalfSem.at_ 0 = (DLat 0).bot := by
        change (appInf ((embed 0).fn (DLat 0).bot) ((embed 0).fn (DLat 0).bot)).at_ 0 = _
        rw [hbot_emb, happ_bot]; rfl
      rw [h0]
      change (appInf ((embed 0).fn (DLat 0).bot) ((embed 0).fn (DLat 0).bot)).at_ 0 = _
      rw [hbot_emb, happ_bot]; rfl
    | succ k' =>
      change (appInf ((embed (k' + 1)).fn (omegaHalfSem.at_ (k' + 1)))
        ((embed (k' + 1)).fn (omegaHalfSem.at_ (k' + 1)))).at_ (k' + 1) = (DLat (k' + 1)).bot
      change (DLat (k' + 1)).sup (fun m => (shift m (k' + 1)).fn
          (((shift (k' + 1) (m + 1)).fn (omegaHalfSem.at_ (k' + 1))).fn
            ((shift (k' + 1) m).fn (omegaHalfSem.at_ (k' + 1))))) = (DLat (k' + 1)).bot
      have hall_bot : ∀ m,
          (shift m (k' + 1)).fn
            (((shift (k' + 1) (m + 1)).fn (omegaHalfSem.at_ (k' + 1))).fn
              ((shift (k' + 1) m).fn (omegaHalfSem.at_ (k' + 1)))) = (DLat (k' + 1)).bot := by
        intro m
        by_cases hle : m ≤ k'
        · rw [shift_at_eq_of_le omegaHalfSem (by omega : m + 1 ≤ k' + 1),
              shift_at_eq_of_le omegaHalfSem (by omega : m ≤ k' + 1),
              ih m (by omega), shift_bot]
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (by omega : k' + 1 ≤ m)
          rw [shift_app_self k' (omegaHalfSem.at_ (k' + 1)) r,
              omegaHalfSem.coh k', ih k' (Nat.lt_succ_self k'),
              shift_bot, shift_bot]
      have hfn : (fun m => (shift m (k' + 1)).fn
          (((shift (k' + 1) (m + 1)).fn (omegaHalfSem.at_ (k' + 1))).fn
            ((shift (k' + 1) m).fn (omegaHalfSem.at_ (k' + 1))))) = fun _ => (DLat (k' + 1)).bot :=
        funext hall_bot
      rw [hfn, (DLat (k' + 1)).sup_const]

/-- **Unfalsifiable semantic fact:** `⟦Ω⟧ = ⊥` in Scott's `D_∞`. -/
theorem eval_omega_eq_bot (ρ : Nat → DInf) : eval ρ omegaTerm = DInfLat.bot := by
  have hhalf : eval ρ (.lam (.app (.var 0) (.var 0))) = omegaHalfSem := by
    unfold omegaHalfSem
    change lamInf _ = lamInf _
    congr 1
  change appInf (eval ρ (.lam (.app (.var 0) (.var 0))))
      (eval ρ (.lam (.app (.var 0) (.var 0)))) = DInfLat.bot
  rw [hhalf]
  apply DInf.ext
  intro m
  change (DLat m).sup (fun k => (shift k m).fn ((omegaHalfSem.at_ (k + 1)).fn (omegaHalfSem.at_ k))) =
    (DLat m).bot
  have hfn : (fun k => (shift k m).fn ((omegaHalfSem.at_ (k + 1)).fn (omegaHalfSem.at_ k))) =
      fun _ => (DLat m).bot :=
    funext fun k => by rw [omegaHalfSem_app_bot k, shift_bot]
  rw [hfn, (DLat m).sup_const]

theorem eval_applySpineTerm (ρ : Nat → DInf) (f : ConvTerm) (args : List ConvTerm) :
    eval ρ (applySpineTerm convSyntax .app f args) =
      args.foldl (fun acc a => appInf acc (eval ρ a)) (eval ρ f) := by
  induction args generalizing f with
  | nil => rfl
  | cons a rest ih =>
    rw [applySpineTerm_cons, List.foldl_cons]
    exact ih (.app f a)

theorem eval_coreStep {d : Nat} {t t' : ConvTerm}
    (hstep : convCoreStep sampleConvEnv d t = some t') (ρ : Nat → DInf) :
    eval ρ t = eval ρ t' := by
  induction t generalizing t' with
  | var _ | const _ | lit _ | lam _ | mkPair _ _ => simp [convCoreStep] at hstep
  | letE val body _ _ =>
    simp only [convCoreStep, Option.some.injEq] at hstep
    subst hstep
    exact (eval_inst0 body val ρ).symm
  | fst s ih =>
    simp only [convCoreStep] at hstep
    cases hs : convCoreStep sampleConvEnv d s with
    | some s' =>
      rw [hs] at hstep
      have h' := Option.some.inj hstep
      rw [← h']
      exact congrArg fstInf (ih hs)
    | none =>
      rw [hs] at hstep
      cases s with
      | mkPair a b =>
        have h' := Option.some.inj hstep
        rw [← h']
        exact fstInf_pairInf (eval ρ a) (eval ρ b)
      | _ => cases hstep
  | snd s ih =>
    simp only [convCoreStep] at hstep
    cases hs : convCoreStep sampleConvEnv d s with
    | some s' =>
      rw [hs] at hstep
      have h' := Option.some.inj hstep
      rw [← h']
      exact congrArg sndInf (ih hs)
    | none =>
      rw [hs] at hstep
      cases s with
      | mkPair a b =>
        have h' := Option.some.inj hstep
        rw [← h']
        exact sndInf_pairInf (eval ρ a) (eval ρ b)
      | _ => cases hstep
  | app f a ihf _ =>
    by_cases hlam : ∃ body, f = .lam body
    · rcases hlam with ⟨body, rfl⟩
      simp only [convCoreStep, Option.some.injEq] at hstep
      subst hstep
      change appInf (lamInf _) (eval ρ a) = _
      rw [appInf_lamInf, eval_inst0]
    · have hnl : ∀ b, f ≠ ConvTerm.lam b := fun b heq => hlam ⟨b, heq⟩
      rw [convCoreStep_app_ne_lam sampleConvEnv d hnl] at hstep
      cases hf : convCoreStep sampleConvEnv d f with
      | none => rw [hf] at hstep; cases hstep
      | some f' =>
        rw [hf] at hstep
        have h' := Option.some.inj hstep
        rw [← h']
        exact congrArg (fun x => appInf x (eval ρ a)) (ihf hf)

theorem eval_deltaStep {d : Nat} {t t' : ConvTerm}
    (hstep : convDeltaSourceStep sampleConvEnv d t = some t') (ρ : Nat → DInf) :
    eval ρ t = eval ρ t' := by
  have hreb := peelAppSpineTerm_rebuild convSyntax .app rfl t
  unfold convDeltaSourceStep at hstep
  dsimp only at hstep
  cases hsp : convSplit (peelAppSpineTerm convSyntax .app t).1 with
  | bvar _ => simp [hsp] at hstep
  | op hd fs =>
    rw [hsp] at hstep
    cases hd with
    | const id =>
      cases fs with
      | cons _ _ => simp at hstep
      | nil =>
        dsimp only at hstep
        cases hc : sampleConvEnv.consts id with
        | none => simp [hc] at hstep
        | some rhs =>
          rw [hc, Option.map_some, Option.some.injEq] at hstep
          subst hstep
          have hhead : (peelAppSpineTerm convSyntax .app t).1 = .const id :=
            convSyntax.split_injective hsp
          conv_lhs => rw [← hreb]
          rw [hhead, eval_applySpineTerm, eval_applySpineTerm]
          have hconst_eq : eval ρ (.const id) = eval ρ rhs := by
            rcases id with _ | _ | _ | _ | id'
            · simp [sampleConvEnv] at hc; subst hc
              exact (eval_omega_eq_bot ρ).symm
            · simp [sampleConvEnv] at hc; subst hc; rfl
            · simp [sampleConvEnv] at hc; subst hc; rfl
            · simp [sampleConvEnv] at hc; subst hc; rfl
            · simp [sampleConvEnv] at hc
          rw [hconst_eq]
    | _ => simp at hstep

/-- Complete nontrivial `DefEqSpec` backed by Scott's `D_∞` model! -/
def convSpec : DefEqSpec convService sampleConvEnv where
  Rel _ t₁ t₂ := ∀ ρ : Nat → DInf, eval ρ t₁ = eval ρ t₂
  refl _ _ _ := rfl
  symm h ρ := (h ρ).symm
  trans h₁ h₂ ρ := (h₁ ρ).trans (h₂ ρ)
  congr := by
    intro d h t₁ t₂ fs₁ fs₂ hs₁ hs₂ _ hall ρ
    cases t₁ <;> cases t₂ <;> simp only [convSyntax, convSplit, NodeForm.op.injEq,
      reduceCtorEq] at hs₁ hs₂
    · obtain ⟨rfl, rfl⟩ := hs₁; obtain ⟨_, rfl⟩ := hs₂
      have h0 := hall 0 _ _ rfl rfl
      have h1 := hall 1 _ _ rfl rfl
      exact congrArg₂ appInf (h0.2 ρ) (h1.2 ρ)
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, rfl⟩ := hs₁; obtain ⟨_, rfl⟩ := hs₂
      have h0 := hall 0 _ _ rfl rfl
      change lamInf _ = lamInf _
      congr 1; apply Hom.ext; intro v
      exact h0.2 (consEnv v ρ)
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, rfl⟩ := hs₁; obtain ⟨_, rfl⟩ := hs₂
      have h0 := hall 0 _ _ rfl rfl
      have h1 := hall 1 _ _ rfl rfl
      change eval (consEnv (eval ρ _) ρ) _ = eval (consEnv (eval ρ _) ρ) _
      rw [h0.2 ρ]
      exact h1.2 (consEnv _ ρ)
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, rfl⟩ := hs₁; obtain ⟨heq, _⟩ := hs₂
      cases ConvHead.const.inj heq; rfl
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, rfl⟩ := hs₁; obtain ⟨_, rfl⟩ := hs₂
      have h0 := hall 0 _ _ rfl rfl
      have h1 := hall 1 _ _ rfl rfl
      exact congrArg₂ pairInf (h0.2 ρ) (h1.2 ρ)
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, rfl⟩ := hs₁; obtain ⟨_, rfl⟩ := hs₂
      have h0 := hall 0 _ _ rfl rfl
      exact congrArg fstInf (h0.2 ρ)
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, rfl⟩ := hs₁; obtain ⟨_, rfl⟩ := hs₂
      have h0 := hall 0 _ _ rfl rfl
      exact congrArg sndInf (h0.2 ρ)
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, _⟩ := hs₁; cases hs₂.1
    · obtain ⟨rfl, rfl⟩ := hs₁; obtain ⟨heq, _⟩ := hs₂
      cases ConvHead.lit.inj heq; rfl
  coreStep_sound hstep ρ := eval_coreStep hstep ρ
  deltaStep_sound := fun {d _ _} hstep ρ => eval_deltaStep (d := d) hstep ρ
  lamEta_sound := by
    intro _ d w₁ w₂ body₁ hlam hbody ρ
    unfold extractLamBodyTerm at hlam
    cases w₁ with
    | lam b =>
      simp [convSyntax, convSplit, convCoreRole] at hlam
      subst hlam
      have hfn : ∀ v, eval (consEnv v ρ) b = appInf (eval ρ w₂) v := by
        intro v
        have hv := hbody (consEnv v ρ)
        change eval (consEnv v ρ) b = appInf (eval (consEnv v ρ) (convLift 0 1 w₂)) v at hv
        rw [eval_lift01 v ρ w₂] at hv
        exact hv
      exact lamInf_appInf (eval ρ w₂) _ hfn
    | _ => simp [convSyntax, convSplit, convCoreRole] at hlam
  structEta_sound := by
    intro d w₁ w₂ pairs hst hall ρ
    change convStructEtaSource sampleConvEnv d w₁ w₂ = some pairs at hst
    unfold convStructEtaSource at hst
    cases w₁ <;> cases w₂ <;> simp [convSplit] at hst
    all_goals
      subst hst
      have h1 := hall _ List.mem_cons_self ρ
      have h2 := hall _ (List.mem_cons_of_mem _ List.mem_cons_self) ρ
      first
        | exact (congrArg₂ pairInf h1 h2).trans (pairInf_fst_snd _)
        | exact (pairInf_fst_snd _).symm.trans (congrArg₂ pairInf h1 h2)

end ScottModel

/-! ### 5.4 Positive and negative controls -/

private theorem defEqPlace_step_struct {wf f d : Nat} {p q w₁ w₂ : Place ConvTerm ConvHead}
    (hr₁ : runWhnf convService.coreSvc sampleConvEnv d wf p = some w₁)
    (hr₂ : runWhnf convService.coreSvc sampleConvEnv d wf q = some w₂)
    (hs : defEqStruct convBacking sampleConvEnv (defEqPlace convService sampleConvEnv wf f) d w₁ w₂ = true) :
    defEqPlace convService sampleConvEnv wf (f + 1) d p q = true := by
  simp only [defEqPlace, Bool.or_eq_true, hr₁, hr₂, defEqWhnfWith]
  exact .inl (.inr (.inr (.inl (.inl (.inl hs)))))

private theorem defEqPlace_step_delta {wf f d : Nat} {p q w₁ w₂ : Place ConvTerm ConvHead}
    (hr₁ : runWhnf convService.coreSvc sampleConvEnv d wf p = some w₁)
    (hr₂ : runWhnf convService.coreSvc sampleConvEnv d wf q = some w₂)
    (hd : defEqLazyDelta convService sampleConvEnv (defEqPlace convService sampleConvEnv wf f) d w₁ w₂ = true) :
    defEqPlace convService sampleConvEnv wf (f + 1) d p q = true := by
  simp only [defEqPlace, Bool.or_eq_true, hr₁, hr₂, defEqWhnfWith]
  exact .inl (.inr (.inr (.inl (.inl (.inr hd)))))

private theorem defEqPlace_step_lamEta {wf f d : Nat} {p q w₁ w₂ : Place ConvTerm ConvHead}
    (hr₁ : runWhnf convService.coreSvc sampleConvEnv d wf p = some w₁)
    (hr₂ : runWhnf convService.coreSvc sampleConvEnv d wf q = some w₂)
    (he : defEqLamEta convService sampleConvEnv (defEqPlace convService sampleConvEnv wf f) d w₁ w₂ = true) :
    defEqPlace convService sampleConvEnv wf (f + 1) d p q = true := by
  simp only [defEqPlace, Bool.or_eq_true, hr₁, hr₂, defEqWhnfWith]
  exact .inl (.inr (.inr (.inl (.inr he))))

private theorem defEqPlace_step_structEta {wf f d : Nat} {p q w₁ w₂ : Place ConvTerm ConvHead}
    (hr₁ : runWhnf convService.coreSvc sampleConvEnv d wf p = some w₁)
    (hr₂ : runWhnf convService.coreSvc sampleConvEnv d wf q = some w₂)
    (hs : defEqStructEta convService sampleConvEnv (defEqPlace convService sampleConvEnv wf f) d w₁ w₂ = true) :
    defEqPlace convService sampleConvEnv wf (f + 1) d p q = true := by
  simp only [defEqPlace, Bool.or_eq_true, hr₁, hr₂, defEqWhnfWith]
  exact .inl (.inr (.inr (.inr hs)))

private theorem defEqPlace_step_shared {wf f d : Nat} {p q : Place ConvTerm ConvHead}
    (hsh : convService.shared sampleConvEnv d p q = true) :
    defEqPlace convService sampleConvEnv wf f d p q = true := by
  cases f with
  | zero => exact hsh
  | succ f' => simp [defEqPlace, hsh]

private theorem defEqPlace_step_whnf_shared {wf f d : Nat} {p q w₁ w₂ : Place ConvTerm ConvHead}
    (hr₁ : runWhnf convService.coreSvc sampleConvEnv d wf p = some w₁)
    (hr₂ : runWhnf convService.coreSvc sampleConvEnv d wf q = some w₂)
    (hsh : convService.shared sampleConvEnv d w₁ w₂ = true) :
    defEqPlace convService sampleConvEnv wf (f + 1) d p q = true := by
  simp only [defEqPlace, Bool.or_eq_true, hr₁, hr₂, hsh, true_or, or_true]

private theorem convService_unfoldOrder (env : ConvEnv) (d : Nat) (w₁ w₂ : Place ConvTerm ConvHead) :
    convService.unfoldOrder env d w₁ w₂ = convUnfoldOrder env d w₁ w₂ := rfl

private theorem convService_deltaStep (env : ConvEnv) (d : Nat) (p : Place ConvTerm ConvHead) :
    convService.deltaStep env d p = convDeltaStep env d p := rfl

private theorem convService_structEta (env : ConvEnv) (d : Nat) (w₁ w₂ : Place ConvTerm ConvHead) :
    convService.structEta env d w₁ w₂ = convStructEta env d w₁ w₂ := rfl

private theorem convService_enableLamEta : convService.enableLamEta = true := rfl

private theorem convService_appHead : convService.coreSvc.appHead = .app := rfl

private theorem peelAppSpine_of_nonApp {d : Nat} {p : Place ConvTerm ConvHead}
    (h : ∀ f a, openLayer convBacking sampleConvEnv d p ≠ .op .app [(0, f), (0, a)]) :
    peelAppSpine convBacking .app sampleConvEnv d p = (p, []) := by
  rw [peelAppSpine]
  split
  · rename_i hd f a ho
    by_cases heq : hd = .app
    · subst heq; exact absurd ho (h f a)
    · have hne : (hd == .app) = false := beq_false_of_ne heq
      simp [hne]
  · rfl

private theorem peelAppSpine_of_app {d : Nat} {p f a : Place ConvTerm ConvHead}
    (ho : openLayer convBacking sampleConvEnv d p = .op .app [(0, f), (0, a)]) :
    peelAppSpine convBacking .app sampleConvEnv d p =
      ((peelAppSpine convBacking .app sampleConvEnv d f).1,
       (peelAppSpine convBacking .app sampleConvEnv d f).2 ++ [a]) := by
  rw [peelAppSpine]
  split
  · rename_i hd f' a' ho'
    rw [ho] at ho'
    simp only [NodeForm.op.injEq, List.cons.injEq, Prod.mk.injEq, and_true, true_and] at ho'
    obtain ⟨rfl, rfl, rfl⟩ := ho'
    rfl
  · rename_i hne
    exact False.elim (hne .app f a ho)

/-- **Positive Control 1 (Lazy `δ` without unnecessary unfolding or touching `Ω`):**
`app (const 0) (clos Ω)` vs `app (const 0) (clos Ω)` (stored as two syntactically
distinct outer `Place`s so outer `shared` does NOT fire!) where `const 0 := Ω`
is a diverging definition. `defEqPlace` succeeds in `(whnfFuel = 6, fuel = 2)`
via structural descent + `shared` on `clos Ω` WITHOUT unfolding `const 0` and
WITHOUT evaluating `Ω`. -/
theorem positive_lazy_delta_skips_unfold_and_omega :
    let p₁ : Place ConvTerm ConvHead :=
      .app .app [.clos (.const 0) [] 0, .clos omegaTerm [] 0]
    let p₂ : Place ConvTerm ConvHead :=
      .clos (.app (.const 0) omegaTerm) [] 0
    convShared sampleConvEnv 0 p₁ p₂ = false ∧
    defEqPlace convService sampleConvEnv 6 2 0 p₁ p₂ = true ∧
    AlgDefEq convService sampleConvEnv 0 (.app (.const 0) omegaTerm) (.app (.const 0) omegaTerm) := by
  dsimp only
  let p₁ : Place ConvTerm ConvHead := .app .app [.clos (.const 0) [] 0, .clos omegaTerm [] 0]
  let p₂ : Place ConvTerm ConvHead := .clos (.app (.const 0) omegaTerm) [] 0
  have hsh : convShared sampleConvEnv 0 p₁ p₂ = false := rfl
  have hok : defEqPlace convService sampleConvEnv 6 2 0 p₁ p₂ = true := by
    simp [p₁, p₂, defEqPlace, defEqWhnfWith, defEqStruct, eqFieldsConv,
      runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet, openLayer,
      Place.enterBinders, convService, convCoreService, convBacking,
      convCoreRole, convShared, convCoreDemand, convSplit, sampleConvEnv]
  exact ⟨hsh, hok, .refl 0 _⟩

/-- **Positive Control 2 (Lazy `δ` on head mismatch and height-ordered unfolding):**
1. `const 2` (`idAlias := const 1 := λ x. x`) is equated with `lam (var 0)`
   by lazily unfolding `const 2 → const 1 → λ x. x` even though `coreSvc` has
   NO `δ` unfolding;
2. `app (const 3) (lit 1)` vs `app (const 3) (lit 2)` (`const 3 := λ _. lit 0`)
   fails structural comparison on `lit 1 ≠ lit 2`, then falls through to
   height-ordered `.both` lazy `δ`, core-WHNFs both sides to `lit 0`, and
   succeeds. -/
theorem positive_lazy_delta_unfolds_on_head_mismatch :
    (defEqPlace convService sampleConvEnv 10 4 0
        (.clos (.const 2) [] 0) (.clos (.lam (.var 0)) [] 0) = true ∧
      AlgDefEq convService sampleConvEnv 0 (.const 2) (.lam (.var 0))) ∧
    (defEqPlace convService sampleConvEnv 10 4 0
        (.clos (.app (.const 3) (.lit 1)) [] 0)
        (.clos (.app (.const 3) (.lit 2)) [] 0) = true ∧
      AlgDefEq convService sampleConvEnv 0 (.app (.const 3) (.lit 1)) (.app (.const 3) (.lit 2))) := by
  have h1 : defEqPlace convService sampleConvEnv 10 4 0
      (.clos (.const 2) [] 0) (.clos (.lam (.var 0)) [] 0) = true := by
    have hw2 : runWhnf convService.coreSvc sampleConvEnv 0 10 (.clos (.const 2) [] 0) =
        some (.clos (.const 2) [] 0) := by
      simp [runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet, openLayer,
        convService, convCoreService, convBacking, convCoreRole, convCoreDemand, convSplit]
    have hw1 : runWhnf convService.coreSvc sampleConvEnv 0 10 (.clos (.const 1) [] 0) =
        some (.clos (.const 1) [] 0) := by
      simp [runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet, openLayer,
        convService, convCoreService, convBacking, convCoreRole, convCoreDemand, convSplit]
    have hwL : runWhnf convService.coreSvc sampleConvEnv 0 10 (.clos (.lam (.var 0)) [] 0) =
        some (.clos (.lam (.var 0)) [] 0) := by
      simp [runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
        convBacking, convCoreRole, convSplit]
    have hp2 : peelAppSpine convBacking .app sampleConvEnv 0 (.clos (.const 2) [] 0) =
        (.clos (.const 2) [] 0, []) :=
      peelAppSpine_of_nonApp fun f a h => by simp [openLayer, convBacking, convSplit] at h
    have hp1 : peelAppSpine convBacking .app sampleConvEnv 0 (.clos (.const 1) [] 0) =
        (.clos (.const 1) [] 0, []) :=
      peelAppSpine_of_nonApp fun f a h => by simp [openLayer, convBacking, convSplit] at h
    have hpL : peelAppSpine convBacking .app sampleConvEnv 0 (.clos (.lam (.var 0)) [] 0) =
        (.clos (.lam (.var 0)) [] 0, []) :=
      peelAppSpine_of_nonApp fun f a h => by simp [openLayer, convBacking, convSplit] at h
    have hord2 : convUnfoldOrder sampleConvEnv 0 (.clos (.const 2) [] 0) (.clos (.lam (.var 0)) [] 0) = .left := by
      unfold convUnfoldOrder convHeadDeltaHeight; dsimp only; rw [hp2, hpL]
      simp [openLayer, convBacking, convSplit, sampleConvEnv, compareHeights]
    have hdel2 : convDeltaStep sampleConvEnv 0 (.clos (.const 2) [] 0) = some (.clos (.const 1) [] 0) := by
      unfold convDeltaStep; dsimp only; rw [hp2]
      simp [openLayer, convBacking, convSplit, sampleConvEnv, applySpinePlace]
    have hord1 : convUnfoldOrder sampleConvEnv 0 (.clos (.const 1) [] 0) (.clos (.lam (.var 0)) [] 0) = .left := by
      unfold convUnfoldOrder convHeadDeltaHeight; dsimp only; rw [hp1, hpL]
      simp [openLayer, convBacking, convSplit, sampleConvEnv, compareHeights]
    have hdel1 : convDeltaStep sampleConvEnv 0 (.clos (.const 1) [] 0) = some (.clos (.lam (.var 0)) [] 0) := by
      unfold convDeltaStep; dsimp only; rw [hp1]
      simp [openLayer, convBacking, convSplit, sampleConvEnv, applySpinePlace]
    apply defEqPlace_step_delta hw2 hwL
    simp only [defEqLazyDelta, convService_unfoldOrder, convService_deltaStep, hord2, hdel2]
    apply defEqPlace_step_delta hw1 hwL
    simp only [defEqLazyDelta, convService_unfoldOrder, convService_deltaStep, hord1, hdel1]
    exact defEqPlace_step_shared (by rfl)
  have h2 : defEqPlace convService sampleConvEnv 10 4 0
      (.clos (.app (.const 3) (.lit 1)) [] 0)
      (.clos (.app (.const 3) (.lit 2)) [] 0) = true := by
    let w1 : Place ConvTerm ConvHead := .app .app [.clos (.const 3) [] 0, .clos (.lit 1) [] 0]
    let w2 : Place ConvTerm ConvHead := .app .app [.clos (.const 3) [] 0, .clos (.lit 2) [] 0]
    have hw1 : runWhnf convService.coreSvc sampleConvEnv 0 10 (.clos (.app (.const 3) (.lit 1)) [] 0) =
        some w1 := by
      simp [w1, runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet, openLayer,
        convService, convCoreService, convBacking, convCoreRole, convCoreDemand, convSplit]
    have hw2 : runWhnf convService.coreSvc sampleConvEnv 0 10 (.clos (.app (.const 3) (.lit 2)) [] 0) =
        some w2 := by
      simp [w2, runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet, openLayer,
        convService, convCoreService, convBacking, convCoreRole, convCoreDemand, convSplit]
    have hp3 : peelAppSpine convBacking .app sampleConvEnv 0 (.clos (.const 3) [] 0) =
        (.clos (.const 3) [] 0, []) :=
      peelAppSpine_of_nonApp fun f a h => by simp [openLayer, convBacking, convSplit] at h
    have hpw1 : peelAppSpine convBacking .app sampleConvEnv 0 w1 =
        (.clos (.const 3) [] 0, [.clos (.lit 1) [] 0]) := by
      have ho : openLayer convBacking sampleConvEnv 0 w1 =
          .op .app [(0, .clos (.const 3) [] 0), (0, .clos (.lit 1) [] 0)] := by
        simp [w1, openLayer]
      rw [peelAppSpine_of_app ho, hp3]; rfl
    have hpw2 : peelAppSpine convBacking .app sampleConvEnv 0 w2 =
        (.clos (.const 3) [] 0, [.clos (.lit 2) [] 0]) := by
      have ho : openLayer convBacking sampleConvEnv 0 w2 =
          .op .app [(0, .clos (.const 3) [] 0), (0, .clos (.lit 2) [] 0)] := by
        simp [w2, openLayer]
      rw [peelAppSpine_of_app ho, hp3]; rfl
    have hord3 : convUnfoldOrder sampleConvEnv 0 w1 w2 = .both := by
      unfold convUnfoldOrder convHeadDeltaHeight; dsimp only; rw [hpw1, hpw2]
      simp [openLayer, convBacking, convSplit, sampleConvEnv, compareHeights]
    have hdel3a : convDeltaStep sampleConvEnv 0 w1 =
        some (.app .app [.clos (.lam (.lit 0)) [] 0, .clos (.lit 1) [] 0]) := by
      unfold convDeltaStep; dsimp only; rw [hpw1]
      simp [openLayer, convBacking, convSplit, sampleConvEnv, applySpinePlace]
    have hdel3b : convDeltaStep sampleConvEnv 0 w2 =
        some (.app .app [.clos (.lam (.lit 0)) [] 0, .clos (.lit 2) [] 0]) := by
      unfold convDeltaStep; dsimp only; rw [hpw2]
      simp [openLayer, convBacking, convSplit, sampleConvEnv, applySpinePlace]
    apply defEqPlace_step_delta hw1 hw2
    simp only [defEqLazyDelta, convService_unfoldOrder, convService_deltaStep, hord3, hdel3a, hdel3b]
    have hr1 : runWhnf convService.coreSvc sampleConvEnv 0 10
        (.app .app [.clos (.lam (.lit 0)) [] 0, .clos (.lit 1) [] 0]) =
        some (.clos (.lit 0) [.clos (.lit 1) [] 0] 0) := by
      simp [runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet, openLayer,
        convService, convCoreService, convBacking, convCoreRole, convCoreDemand, convSplit]
    have hr2 : runWhnf convService.coreSvc sampleConvEnv 0 10
        (.app .app [.clos (.lam (.lit 0)) [] 0, .clos (.lit 2) [] 0]) =
        some (.clos (.lit 0) [.clos (.lit 2) [] 0] 0) := by
      simp [runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet, openLayer,
        convService, convCoreService, convBacking, convCoreRole, convCoreDemand, convSplit]
    apply defEqPlace_step_struct hr1 hr2
    simp [defEqStruct, eqFieldsConv, openLayer, convBacking, convSplit]
  have ha1 := defEqPlace_to_alg convService sampleConvEnv 10 4 0
    (conv_clos_nil_valid 0 (.const 2)) (conv_clos_nil_valid 0 (.lam (.var 0))) h1
  have ha2 := defEqPlace_to_alg convService sampleConvEnv 10 4 0
    (conv_clos_nil_valid 0 (.app (.const 3) (.lit 1)))
    (conv_clos_nil_valid 0 (.app (.const 3) (.lit 2))) h2
  rw [conv_denoteAt_clos_nil, conv_denoteAt_clos_nil] at ha1 ha2
  exact ⟨⟨h1, ha1⟩, ⟨h2, ha2⟩⟩

/-- **Positive Control 3 (Zero-copy `λ`-`η` under binders):**
At depth `d = 1`, `lam (app (rigid 0) (bvar 0))` (represented as closure
`.clos (.lam (.app (.var 1) (.var 0))) [.rigid 0] 1`) is equated with `.rigid 0`
via zero-copy `λ`-`η`, comparing the opened body against
`.app .app [.rigid 0, .rigid 1]` at depth `d = 2` with zero shifting. -/
theorem positive_zero_copy_lam_eta_under_binders :
    let lhs : Place ConvTerm ConvHead :=
      .clos (.lam (.app (.var 1) (.var 0))) [.rigid 0] 1
    let rhs : Place ConvTerm ConvHead := .rigid 0
    defEqPlace convService sampleConvEnv 10 4 1 lhs rhs = true ∧
    AlgDefEq convService sampleConvEnv 1
      (Places.denoteAt convBacking sampleConvEnv 1 lhs)
      (Places.denoteAt convBacking sampleConvEnv 1 rhs) ∧
    Places.denoteAt convBacking sampleConvEnv 1 lhs = .lam (.app (.var 1) (.var 0)) ∧
    Places.denoteAt convBacking sampleConvEnv 1 rhs = .var 0 := by
  dsimp only
  let lhs : Place ConvTerm ConvHead := .clos (.lam (.app (.var 1) (.var 0))) [.rigid 0] 1
  let rhs : Place ConvTerm ConvHead := .rigid 0
  have hok : defEqPlace convService sampleConvEnv 10 4 1 lhs rhs = true := by
    have hwl : runWhnf convService.coreSvc sampleConvEnv 1 10 lhs = some lhs := by
      simp [lhs, runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
        convBacking, convCoreRole, convSplit]
    have hwr : runWhnf convService.coreSvc sampleConvEnv 1 10 rhs = some rhs := by
      simp [rhs, runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
        convService, convCoreService]
    apply defEqPlace_step_lamEta hwl hwr
    have hel : extractLamBody convBacking convCoreRole sampleConvEnv 1 lhs =
        some (.clos (.app (.var 1) (.var 0)) [.rigid 1, .rigid 0] 1) := by
      simp [lhs, extractLamBody, openLayer, convBacking, convCoreRole, convSplit,
        Place.enterBinders, freshRigids]
    have her : extractLamBody convBacking convCoreRole sampleConvEnv 1 rhs = none := by
      simp [rhs, extractLamBody, openLayer]
    simp only [defEqLamEta, convService_enableLamEta, convService_appHead,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, hel, her]
    have hwb1 : runWhnf convService.coreSvc sampleConvEnv 2 10
        (.clos (.app (.var 1) (.var 0)) [.rigid 1, .rigid 0] 1) =
        some (.app .app [.rigid 0, .clos (.var 0) [.rigid 1, .rigid 0] 1]) := by
      simp [runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
        convService, convCoreService, convBacking, convCoreRole, convSplit]
    have hwb2 : runWhnf convService.coreSvc sampleConvEnv 2 10
        (.app .app [.rigid 0, .rigid 1]) = some (.app .app [.rigid 0, .rigid 1]) := by
      simp [runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
        convService, convCoreService, convCoreRole]
    apply defEqPlace_step_struct hwb1 hwb2
    have hchild0 : defEqPlace convService sampleConvEnv 10 2 2 (.rigid 0) (.rigid 0) = true :=
      defEqPlace_step_shared (by rfl)
    have hchild1 : defEqPlace convService sampleConvEnv 10 2 2
        (.clos (.var 0) [.rigid 1, .rigid 0] 1) (.rigid 1) = true := by
      have hw1 : runWhnf convService.coreSvc sampleConvEnv 2 10
          (.clos (.var 0) [.rigid 1, .rigid 0] 1) = some (.rigid 1) := by
        simp [runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
          convService, convCoreService, convBacking, convSplit]
      have hw2 : runWhnf convService.coreSvc sampleConvEnv 2 10 (.rigid 1) = some (.rigid 1) := by
        simp [runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
          convService, convCoreService]
      exact defEqPlace_step_whnf_shared hw1 hw2 (by rfl)
    simp [defEqStruct, eqFieldsConv, openLayer, hchild0, hchild1]
  have hlhs_v : lhs.Valid convSyntax 1 :=
    ⟨by rw [Place.wf_clos]; exact ⟨Nat.le_refl 1, fun q hq => by
       simp only [List.mem_singleton] at hq; subst hq; rw [Place.wf_rigid]; omega⟩,
     by rw [Place.wellShaped_clos]; intro q hq
        simp only [List.mem_singleton] at hq; subst hq; rw [Place.wellShaped_rigid]; trivial⟩
  have hrhs_v : rhs.Valid convSyntax 1 :=
    ⟨by rw [Place.wf_rigid]; omega, by rw [Place.wellShaped_rigid]; trivial⟩
  have halg := defEqPlace_to_alg convService sampleConvEnv 10 4 1 hlhs_v hrhs_v hok
  have hdl : Places.denoteAt convBacking sampleConvEnv 1 lhs = .lam (.app (.var 1) (.var 0)) := by
    simp [lhs, denoteAt_clos, denoteAt_rigid, convBacking, convSyntax, convSubst, convLift, upN]
  have hdr : Places.denoteAt convBacking sampleConvEnv 1 rhs = .var 0 := by
    rw [denoteAt_rigid]; rfl
  exact ⟨hok, halg, hdl, hdr⟩

/-- **Positive Control 4 (Zero-copy `struct`-`η`):**
At depth `d = 1`, `mkPair (fst (rigid 0)) (snd (rigid 0))` is equated with
`rigid 0` via zero-copy `struct`-`η`, emitting field pairs
`(fst (rigid 0), fst (rigid 0))` and `(snd (rigid 0), snd (rigid 0))` at `d = 1`. -/
theorem positive_zero_copy_struct_eta :
    let lhs : Place ConvTerm ConvHead :=
      .app .mkPair [.app .fst [.rigid 0], .app .snd [.rigid 0]]
    let rhs : Place ConvTerm ConvHead := .rigid 0
    defEqPlace convService sampleConvEnv 10 4 1 lhs rhs = true ∧
    AlgDefEq convService sampleConvEnv 1
      (Places.denoteAt convBacking sampleConvEnv 1 lhs)
      (Places.denoteAt convBacking sampleConvEnv 1 rhs) ∧
    Places.denoteAt convBacking sampleConvEnv 1 lhs = .mkPair (.fst (.var 0)) (.snd (.var 0)) ∧
    Places.denoteAt convBacking sampleConvEnv 1 rhs = .var 0 := by
  dsimp only
  let lhs : Place ConvTerm ConvHead := .app .mkPair [.app .fst [.rigid 0], .app .snd [.rigid 0]]
  let rhs : Place ConvTerm ConvHead := .rigid 0
  have hok : defEqPlace convService sampleConvEnv 10 4 1 lhs rhs = true := by
    have hwl : runWhnf convService.coreSvc sampleConvEnv 1 10 lhs = some lhs := by
      simp [lhs, runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet, openLayer,
        convService, convCoreService, convCoreRole, convCoreDemand]
    have hwr : runWhnf convService.coreSvc sampleConvEnv 1 10 rhs = some rhs := by
      simp [rhs, runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
        convService, convCoreService]
    apply defEqPlace_step_structEta hwl hwr
    have hfst_w : runWhnf convService.coreSvc sampleConvEnv 1 10 (.app .fst [.rigid 0]) =
        some (.app .fst [.rigid 0]) := by
      simp [runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet, openLayer,
        rebuildStrictPlace, convService, convCoreService, convCoreRole,
        convCoreDemand, convCoreFireStrict]
    have hsnd_w : runWhnf convService.coreSvc sampleConvEnv 1 10 (.app .snd [.rigid 0]) =
        some (.app .snd [.rigid 0]) := by
      simp [runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet, openLayer,
        rebuildStrictPlace, convService, convCoreService, convCoreRole,
        convCoreDemand, convCoreFireStrict]
    have hfst_eq : defEqPlace convService sampleConvEnv 10 3 1
        (.app .fst [.rigid 0]) (.app .fst [.rigid 0]) = true := by
      apply defEqPlace_step_struct hfst_w hfst_w
      simp [defEqStruct, eqFieldsConv, openLayer, defEqPlace_step_shared (by rfl :
        convService.shared sampleConvEnv 1 (.rigid 0) (.rigid 0) = true)]
    have hsnd_eq : defEqPlace convService sampleConvEnv 10 3 1
        (.app .snd [.rigid 0]) (.app .snd [.rigid 0]) = true := by
      apply defEqPlace_step_struct hsnd_w hsnd_w
      simp [defEqStruct, eqFieldsConv, openLayer, defEqPlace_step_shared (by rfl :
        convService.shared sampleConvEnv 1 (.rigid 0) (.rigid 0) = true)]
    have hst : convStructEta sampleConvEnv 1 lhs rhs =
        some [(.app .fst [.rigid 0], .app .fst [.rigid 0]),
              (.app .snd [.rigid 0], .app .snd [.rigid 0])] := by
      simp [lhs, rhs, convStructEta, openLayer]
    simp only [defEqStructEta, convService_structEta, hst, eqPairsConv, hfst_eq, hsnd_eq,
      Bool.and_self]
  have hrhs_v : rhs.Valid convSyntax 1 :=
    ⟨by rw [Place.wf_rigid]; omega, by rw [Place.wellShaped_rigid]; trivial⟩
  have hfst_v : (Place.app (Node := ConvTerm) .fst [.rigid 0]).Valid convSyntax 1 :=
    ⟨by rw [Place.wf_app]; intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact hrhs_v.1,
     by rw [Place.wellShaped_app]; exact ⟨rfl, fun q hq => by
       simp only [List.mem_singleton] at hq; subst hq; exact hrhs_v.2⟩⟩
  have hsnd_v : (Place.app (Node := ConvTerm) .snd [.rigid 0]).Valid convSyntax 1 :=
    ⟨by rw [Place.wf_app]; intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact hrhs_v.1,
     by rw [Place.wellShaped_app]; exact ⟨rfl, fun q hq => by
       simp only [List.mem_singleton] at hq; subst hq; exact hrhs_v.2⟩⟩
  have hlhs_v : lhs.Valid convSyntax 1 :=
    ⟨by rw [Place.wf_app]; intro q hq; rcases List.mem_cons.mp hq with rfl | hq
        · exact hfst_v.1
        · simp only [List.mem_singleton] at hq; subst hq; exact hsnd_v.1,
     by rw [Place.wellShaped_app]; refine ⟨rfl, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hfst_v.2
        · simp only [List.mem_singleton] at hq; subst hq; exact hsnd_v.2⟩
  have halg := defEqPlace_to_alg convService sampleConvEnv 10 4 1 hlhs_v hrhs_v hok
  have hdl : Places.denoteAt convBacking sampleConvEnv 1 lhs =
      .mkPair (.fst (.var 0)) (.snd (.var 0)) := by
    dsimp only [lhs]
    rw [denoteAt_app, List.map_cons, List.map_cons, List.map_nil,
        denoteAt_app, denoteAt_app, List.map_cons, List.map_nil,
        denoteAt_rigid]
    rfl
  have hdr : Places.denoteAt convBacking sampleConvEnv 1 rhs = .var 0 := by
    rw [denoteAt_rigid]; rfl
  exact ⟨hok, halg, hdl, hdr⟩

/-- **Negative Control 1 (Non-equal terms rejected for ALL `(whnfFuel, fuel)`):**
Proved via `defEqPlace_sound` against Scott's `D_∞` model (`convSpec`), NOT a
single fixed fuel:
1. `lit 3` vs `lit 4` returns `false` for all `(wf, f)`;
2. `lam (bvar 0)` vs `lam (rigid 0)` at depth `d = 1` returns `false` for all
   `(wf, f)`. -/
theorem negative_non_equal_rejected_all_fuel :
    (∀ wf f, defEqPlace convService sampleConvEnv wf f 0
      (.clos (.lit 3) [] 0) (.clos (.lit 4) [] 0) = false) ∧
    (∀ wf f, defEqPlace convService sampleConvEnv wf f 1
      (.clos (.lam (.var 0)) [] 1)
      (.clos (.lam (.var 1)) [.rigid 0] 1) = false) := by
  constructor
  · intro wf f
    cases h : defEqPlace convService sampleConvEnv wf f 0
        (.clos (.lit 3) [] 0) (.clos (.lit 4) [] 0) with
    | false => rfl
    | true =>
      have hsem := defEqPlace_sound convService sampleConvEnv ScottModel.convSpec wf f 0
        (conv_clos_nil_valid 0 (.lit 3)) (conv_clos_nil_valid 0 (.lit 4)) h
      rw [conv_denoteAt_clos_nil, conv_denoteAt_clos_nil] at hsem
      change ∀ ρ, ScottModel.eval ρ (.lit 3) = ScottModel.eval ρ (.lit 4) at hsem
      have heq := hsem (fun _ => ScottModel.DInfLat.bot)
      exact absurd heq (ScottModel.litSem_ne (by decide : (3 : Nat) ≠ 4))
  · intro wf f
    let p₁ : Place ConvTerm ConvHead := .clos (.lam (.var 0)) [] 1
    let p₂ : Place ConvTerm ConvHead := .clos (.lam (.var 1)) [.rigid 0] 1
    cases h : defEqPlace convService sampleConvEnv wf f 1 p₁ p₂ with
    | false => rfl
    | true =>
      have hp₁ : p₁.Valid convSyntax 1 := conv_clos_nil_valid 1 (.lam (.var 0))
      have hp₂ : p₂.Valid convSyntax 1 :=
        ⟨by rw [Place.wf_clos]; exact ⟨Nat.le_refl 1, fun q hq => by
           simp only [List.mem_singleton] at hq; subst hq; rw [Place.wf_rigid]; omega⟩,
         by rw [Place.wellShaped_clos]; intro q hq
            simp only [List.mem_singleton] at hq; subst hq; rw [Place.wellShaped_rigid]; trivial⟩
      have hsem := defEqPlace_sound convService sampleConvEnv ScottModel.convSpec wf f 1 hp₁ hp₂ h
      have hd₁ : Places.denoteAt convBacking sampleConvEnv 1 p₁ = .lam (.var 0) :=
        conv_denoteAt_clos_nil sampleConvEnv 1 (.lam (.var 0))
      have hd₂ : Places.denoteAt convBacking sampleConvEnv 1 p₂ = .lam (.var 1) := by
        simp [p₂, denoteAt_clos, denoteAt_rigid, convBacking, convSyntax, convSubst, convLift, upN]
      rw [hd₁, hd₂] at hsem
      change ∀ ρ, ScottModel.eval ρ (.lam (.var 0)) = ScottModel.eval ρ (.lam (.var 1)) at hsem
      have happ := congrArg (fun fn => ScottModel.appInf fn (ScottModel.litSem 0))
        (hsem (fun _ => ScottModel.DInfLat.bot))
      change ScottModel.appInf (ScottModel.lamInf _) (ScottModel.litSem 0) =
        ScottModel.appInf (ScottModel.lamInf _) (ScottModel.litSem 0) at happ
      rw [ScottModel.appInf_lamInf, ScottModel.appInf_lamInf] at happ
      exact absurd happ (ScottModel.litSem_ne_bot 0)

/-- **Negative Control 2 (Divergent non-shared `Ω` vs `lit 0` rejected for ALL fuel):**
Proved via `defEqPlace_sound` and `eval_omega_eq_bot`: `⟦Ω⟧ = ⊥ ≠ ⟦lit 0⟧`. -/
theorem negative_divergent_omega_vs_lit_rejected_all_fuel :
    ∀ wf f, defEqPlace convService sampleConvEnv wf f 0
      (.clos omegaTerm [] 0) (.clos (.lit 0) [] 0) = false := by
  intro wf f
  cases h : defEqPlace convService sampleConvEnv wf f 0
      (.clos omegaTerm [] 0) (.clos (.lit 0) [] 0) with
  | false => rfl
  | true =>
    have hsem := defEqPlace_sound convService sampleConvEnv ScottModel.convSpec wf f 0
      (conv_clos_nil_valid 0 omegaTerm) (conv_clos_nil_valid 0 (.lit 0)) h
    rw [conv_denoteAt_clos_nil, conv_denoteAt_clos_nil] at hsem
    change ∀ ρ, ScottModel.eval ρ omegaTerm = ScottModel.eval ρ (.lit 0) at hsem
    have heq := hsem (fun _ => ScottModel.DInfLat.bot)
    have hbot : ScottModel.DInfLat.bot = ScottModel.litSem 0 :=
      (ScottModel.eval_omega_eq_bot (fun _ => ScottModel.DInfLat.bot)).symm.trans heq
    exact absurd hbot.symm (ScottModel.litSem_ne_bot 0)

end Controls

end Mettapedia.Machines.Places.DefEq
