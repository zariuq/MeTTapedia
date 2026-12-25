module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Recognition.SelectionEffective
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.SelectionLifting
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClauseReading

/-!
# Saturation of non-ground clauses

This module settles the exact trust boundary between **ground-instance saturation**, **sorted
(predicate-logic) non-ground saturation**, and **unsorted `Sp`-as-function non-ground saturation**
for the clocked Horn equality clause set `outBodies S`:

1. **Explicit non-ground clauses and computable non-ground selection** (`outNClauses S`,
   `clockedNSel`): translates the 20 + `S.rules.length` final schemas into `NClause sig`, with
   `clockedNSel` selecting the first literal on clauses 9..19 (matching Vampire's marked literals)
   and `none` on clauses 0..8 and the rule equations.
2. **Positive theorem — sorted (`Data`) non-ground saturation (`outNClauses_dataNSelSaturated`)**:
   In TPTP first-order predicate logic, `sep` is a unary predicate symbol rather than a function
   symbol, so variables range strictly over `Data` terms (terms without `sep` or `tt`). We define
   `groundDataInstances`, `DataNSelSaturated`, and the computable induced selection
   `effectiveSel`, and prove:
   * `groundDataInstances_outNClauses`: the `Data`-ground instances of `outNClauses S` are
     identically `Clauses.final S`.
   * `outNClauses_dataNSelSaturated`: for every `S` with `S.check M = true` (hence every instance
     of `queryGate` and `restartSystem`) and every `StableOrder sig`, `outNClauses S` is non-ground saturated with
     selection `clockedNSel` over `Data`-groundings (`DataNSelSaturated`).
   * `DataNSelSaturated.selSaturated`: conversely, `DataNSelSaturated` lifts to ground
     `SelSaturated` on `groundDataInstances N` (the exact sorted counterpart of
     `SelectionLifting.NSelSaturated.selSaturated`).
3. **Negative theorem — exact unsorted separation (`outNClauses_not_unsorted_NSelSaturated`)**:
   If instead `sep` is encoded as a function symbol in an unsorted single-sorted term algebra
   (`SelectionLifting.NSelSaturated`, allowing variables to be instantiated by `Sp`-containing terms),
   then for every `GroundedOrder sig` linked to the clocked LPO order, `outNClauses parity` is
   not `NSelSaturated`. Specifically, superposition of `run(s(T), C) = run(T, step(C))` into
   `sep(C) = tt ∨ h0 ≠ run(T, C)` fires non-ground with MGU `T ↦ s(T')`, and at the unsorted
   grounding `T' ↦ sep(tt), C ↦ tt` its conclusion `sep(tt) = tt ∨ h0 ≠ run(sep(tt), step(tt))`
   is falsified by an explicit 8-element congruence model satisfying every clause `< M` in
   `groundInstances {C | C ∈ outNClauses parity}`.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP (LPSignature GroundTerm Term Grounding Subst)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Resolution (A)
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree (BTree BPat)
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

/-! ## Non-ground terms and clauses for `outBodies S` -/

abbrev nvT : Term sig := .var 0
abbrev nvC : Term sig := .var 1
abbrev nvU : Term sig := .var 2

abbrev ntTt : Term sig := .const .tt
abbrev ntL : Term sig := .const .l
abbrev ntZ : Term sig := .const .z
abbrev ntH0 : Term sig := .const .h0
abbrev ntH1 : Term sig := .const .h1

def ntP (a b : Term sig) : Term sig := .app .p ![a, b]
def ntSt (x : Term sig) : Term sig := .app .step ![x]
def ntRn (t x : Term sig) : Term sig := .app .run ![t, x]
def ntSc (t : Term sig) : Term sig := .app .s ![t]
def ntSp (x : Term sig) : Term sig := .app .sep ![x]

def ntPat : BPat → Term sig
  | .var n => .var n
  | .leaf => ntL
  | .pair a b => ntP (ntPat a) (ntPat b)

def ntEmb (t : BTree) : Term sig := ntPat (BPat.ofTree t)
def ntH (o : BTree) : Term sig := ntSt (ntEmb o)

abbrev nEq (a b : Term sig) : NLit sig := ⟨false, a, b⟩
abbrev nNe (a b : Term sig) : NLit sig := ⟨true, a, b⟩

/-- The 20 fixed clause schemas plus one equation per rule of `S`, as non-ground `NClause sig`s.
Matches `ClauseReading.outBodies S` literal-for-literal in the exact same order. -/
def outNClauses (S : System) : List (NClause sig) :=
  [[nEq (ntRn ntZ nvC) nvC],
   [nEq (ntRn (ntSc nvT) nvC) (ntRn nvT (ntSt nvC))],
   [nEq ntH0 (ntH S.out0)],
   [nEq ntH1 (ntH S.out1)],
   [nEq (ntSt (ntH S.out0)) (ntH S.out0)],
   [nEq (ntSt (ntH S.out1)) (ntH S.out1)],
   [nEq (ntRn nvT (ntH S.out0)) (ntH S.out0)],
   [nEq (ntRn nvT (ntH S.out1)) (ntH S.out1)],
   [nEq (ntSp nvC) ntTt, nNe ntH0 (ntRn nvT nvC)],
   [nNe ntH0 ntH1],
   [nNe (ntH S.out0) (ntH S.out1)],
   [nNe ntH1 (ntRn nvT nvC), nNe (ntSp nvC) ntTt],
   [nNe (ntSp nvC) ntTt, nNe (ntH S.out1) (ntRn nvT nvC)],
   [nNe (ntSp nvC) ntTt, nNe (ntH S.out1) nvC],
   [nNe (ntSp nvC) ntTt, nNe (ntH S.out1) (ntRn nvT (ntSt nvC))],
   [nNe (ntSp (ntH S.out1)) ntTt],
   [nNe (ntH S.out1) nvC, nNe (ntH S.out0) (ntRn nvT nvC)],
   [nNe (ntH S.out1) (ntRn nvT nvC), nNe (ntH S.out0) (ntRn nvU nvC)],
   [nNe (ntH S.out0) (ntRn nvU nvC), nNe (ntH S.out1) (ntRn nvT (ntSt nvC))],
   [nNe (ntH S.out0) nvC, nNe (ntH S.out1) (ntRn nvT (ntSt nvC))]] ++
  S.rules.map fun r => [nEq (ntSt (ntPat r.1)) (ntPat r.2)]

/-- Explicit computable non-ground selection matching Vampire's marks: selects the head literal
iff it is negative (clauses 9..19), and `none` on clauses 0..8 and all rule equations. -/
def clockedNSel : NSel sig where
  sel
    | L :: _ => if L.negative then some L else none
    | [] => none
  mem := by
    intro C K h
    cases C with
    | nil => cases h
    | cons L rest =>
      dsimp only at h
      split at h
      · cases h; exact List.mem_cons_self
      · cases h
  negative := by
    intro C K h
    cases C with
    | nil => cases h
    | cons L rest =>
      dsimp only at h
      split at h
      · next hneg => cases h; exact hneg
      · cases h

/-! ## Grounding lemmas for `outNClauses S` -/

theorem groundTerm_ntP (θ : Grounding sig) (a b : Term sig) :
    θ.groundTerm (ntP a b) = P (θ.groundTerm a) (θ.groundTerm b) := by
  simp only [ntP, Grounding.groundTerm, P]
  congr 1; funext i; fin_cases i <;> rfl

theorem groundTerm_ntSt (θ : Grounding sig) (a : Term sig) :
    θ.groundTerm (ntSt a) = St (θ.groundTerm a) := by
  simp only [ntSt, Grounding.groundTerm, St]
  congr 1; funext i; fin_cases i; rfl

theorem groundTerm_ntSc (θ : Grounding sig) (a : Term sig) :
    θ.groundTerm (ntSc a) = Sc (θ.groundTerm a) := by
  simp only [ntSc, Grounding.groundTerm, Sc]
  congr 1; funext i; fin_cases i; rfl

theorem groundTerm_ntSp (θ : Grounding sig) (a : Term sig) :
    θ.groundTerm (ntSp a) = Sp (θ.groundTerm a) := by
  simp only [ntSp, Grounding.groundTerm, Sp]
  congr 1; funext i; fin_cases i; rfl

theorem groundTerm_ntRn (θ : Grounding sig) (t x : Term sig) :
    θ.groundTerm (ntRn t x) = Rn (θ.groundTerm t) (θ.groundTerm x) := by
  simp only [ntRn, Grounding.groundTerm, Rn]
  congr 1; funext i; fin_cases i <;> rfl

theorem groundTerm_ntPat (θ : Grounding sig) : ∀ p : BPat, θ.groundTerm (ntPat p) = pat θ p
  | .var _ => rfl
  | .leaf => rfl
  | .pair a b => by
    simp only [ntPat, groundTerm_ntP, pat, groundTerm_ntPat θ a, groundTerm_ntPat θ b]

theorem groundTerm_ntEmb (θ : Grounding sig) (t : BTree) : θ.groundTerm (ntEmb t) = emb t :=
  (groundTerm_ntPat θ (BPat.ofTree t)).trans (pat_ofTree θ t)

theorem groundTerm_ntH (θ : Grounding sig) (o : BTree) : θ.groundTerm (ntH o) = H o := by
  simp only [ntH, groundTerm_ntSt, groundTerm_ntEmb]; rfl

/-! ## Sorted (`Data`) ground instances and non-ground saturation -/

/-- The `Data`-sorted ground instances of a set of non-ground clauses (matching TPTP predicate
logic where `sep` is a predicate and variables range over `Data` terms). -/
def groundDataInstances (N : Set (NClause sig)) : Set (Clause T) :=
  {D | ∃ C ∈ N, ∃ θ : Grounding sig, (∀ v, Data (θ v)) ∧ NClause.ground θ C = D}

theorem out_of_outNClauses (S : System) {C : NClause sig} (hC : C ∈ outNClauses S)
    {θ : Grounding sig} (hθ : ∀ v, Data (θ v)) :
    Clauses.Out S (NClause.ground θ C) ((clockedNSel.sel C).map (NLit.ground θ)) := by
  have d0 := hθ 0; have d1 := hθ 1; have d2 := hθ 2
  simp only [outNClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hC
  rcases hC with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl) | ⟨r, hr, rfl⟩
  all_goals
    simp only [NClause.ground, clockedNSel, List.map_cons, List.map_nil, Option.map_some, Option.map_none,
      NLit.ground, Grounding.groundTerm, groundTerm_ntRn, groundTerm_ntSc, groundTerm_ntSt,
      groundTerm_ntSp, groundTerm_ntH, groundTerm_ntPat, ↓reduceIte, Bool.false_eq_true]
  · exact .unit (.runz d1)
  · exact .unit (.runs d0 d1)
  · exact .unit .c0
  · exact .unit .c1
  · exact .unit .st0
  · exact .unit .st1
  · exact .unit (.rn0 d0)
  · exact .unit (.rn1 d0)
  · exact .sep d0 d1
  · exact .dist
  · exact .distH
  · exact .nsep d0 d1
  · exact .nsepH d0 d1
  · exact .nsepZ d1
  · exact .nsepS d0 d1
  · exact .nsepOut
  · exact .zr d0 d1
  · exact .rr d0 d2 d1
  · exact .rs d0 d2 d1
  · exact .zs d0 d1
  · exact .unit (.mach hr hθ)

theorem groundDataInstances_outNClauses (S : System) :
    groundDataInstances {C | C ∈ outNClauses S} = Clauses.final S := by
  ext D
  constructor
  · rintro ⟨C, hC, θ, hθ, rfl⟩
    exact ⟨_, out_of_outNClauses S hC hθ⟩
  · rintro ⟨s, h⟩
    have dL : Data L := by show Con.l ≠ Con.tt; decide
    let g3 (t x u : T) : Grounding sig := fun | 0 => t | 1 => x | _ => u
    have dg3 : ∀ {t x u}, Data t → Data x → Data u → ∀ v, Data (g3 t x u v) := fun ht hx hu v => by
      cases v with | zero => exact ht | succ v => cases v with | zero => exact hx | succ _ => exact hu
    have use : ∀ (i : ℕ) (C : NClause sig), (outNClauses S)[i]? = some C →
        ∀ {t x u : T}, Data t → Data x → Data u → NClause.ground (g3 t x u) C = D →
        D ∈ groundDataInstances {C | C ∈ outNClauses S} :=
      fun _ C hC _ _ _ ht hx hu hEq => ⟨C, List.mem_of_getElem? hC, g3 _ _ _, dg3 ht hx hu, hEq⟩
    cases h with
    | unit h =>
      cases h with
      | runz hx =>
        exact use 0 _ rfl dL hx dL (by
          simp only [NClause.ground, List.map_cons, List.map_nil, NLit.ground, groundTerm_ntRn]
          simp only [Grounding.groundTerm, g3]; rfl)
      | runs ht hx =>
        exact use 1 _ rfl ht hx dL (by
          simp only [NClause.ground, List.map_cons, List.map_nil, NLit.ground, groundTerm_ntRn,
            groundTerm_ntSc, groundTerm_ntSt]
          simp only [Grounding.groundTerm, g3]; rfl)
      | c0 =>
        exact use 2 _ rfl dL dL dL (by
          simp only [NClause.ground, List.map_cons, List.map_nil, NLit.ground, groundTerm_ntH,
            Grounding.groundTerm]; rfl)
      | c1 =>
        exact use 3 _ rfl dL dL dL (by
          simp only [NClause.ground, List.map_cons, List.map_nil, NLit.ground, groundTerm_ntH,
            Grounding.groundTerm]; rfl)
      | st0 =>
        exact use 4 _ rfl dL dL dL (by
          simp only [NClause.ground, List.map_cons, List.map_nil, NLit.ground, groundTerm_ntSt,
            groundTerm_ntH]; rfl)
      | st1 =>
        exact use 5 _ rfl dL dL dL (by
          simp only [NClause.ground, List.map_cons, List.map_nil, NLit.ground, groundTerm_ntSt,
            groundTerm_ntH]; rfl)
      | rn0 ht =>
        exact use 6 _ rfl ht dL dL (by
          simp only [NClause.ground, List.map_cons, List.map_nil, NLit.ground, groundTerm_ntRn,
            groundTerm_ntH]
          simp only [Grounding.groundTerm, g3]; rfl)
      | rn1 ht =>
        exact use 7 _ rfl ht dL dL (by
          simp only [NClause.ground, List.map_cons, List.map_nil, NLit.ground, groundTerm_ntRn,
            groundTerm_ntH]
          simp only [Grounding.groundTerm, g3]; rfl)
      | @mach r hr θ hθ =>
        let θ' : Grounding sig := θ
        refine ⟨[nEq (ntSt (ntPat r.1)) (ntPat r.2)],
          List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩), θ', hθ, ?_⟩
        show (Lit.make false (θ'.groundTerm (ntSt (ntPat r.1))) (θ'.groundTerm (ntPat r.2)) ::ₘ 0 : Clause T) = _
        rw [groundTerm_ntSt, groundTerm_ntPat, groundTerm_ntPat]
    | sep ht hx =>
      exact use 8 _ rfl ht hx dL (by
        simp only [NClause.ground, List.map_cons, List.map_nil, NLit.ground, groundTerm_ntSp,
          groundTerm_ntRn]
        simp only [Grounding.groundTerm, g3]; rfl)
    | dist =>
      exact use 9 _ rfl dL dL dL (by
        simp only [NClause.ground, List.map_cons, List.map_nil, NLit.ground, Grounding.groundTerm]; rfl)
    | distH =>
      exact use 10 _ rfl dL dL dL (by
        simp only [NClause.ground, List.map_cons, List.map_nil, NLit.ground, groundTerm_ntH]; rfl)
    | nsep ht hx =>
      exact use 11 _ rfl ht hx dL (by
        simp only [NClause.ground, List.map_cons, List.map_nil, NLit.ground, groundTerm_ntSp,
          groundTerm_ntRn]
        simp only [Grounding.groundTerm, g3]; rfl)
    | nsepH ht hx =>
      exact use 12 _ rfl ht hx dL (by
        simp only [NClause.ground, List.map_cons, List.map_nil, NLit.ground, groundTerm_ntSp,
          groundTerm_ntRn, groundTerm_ntH]
        simp only [Grounding.groundTerm, g3]; rfl)
    | nsepZ hx =>
      exact use 13 _ rfl dL hx dL (by
        simp only [NClause.ground, List.map_cons, List.map_nil, NLit.ground, groundTerm_ntSp,
          groundTerm_ntH]
        simp only [Grounding.groundTerm, g3]; rfl)
    | nsepS ht hx =>
      exact use 14 _ rfl ht hx dL (by
        simp only [NClause.ground, List.map_cons, List.map_nil, NLit.ground, groundTerm_ntSp,
          groundTerm_ntRn, groundTerm_ntSt, groundTerm_ntH]
        simp only [Grounding.groundTerm, g3]; rfl)
    | nsepOut =>
      exact use 15 _ rfl dL dL dL (by
        simp only [NClause.ground, List.map_cons, List.map_nil, NLit.ground, groundTerm_ntSp,
          groundTerm_ntH, Grounding.groundTerm]; rfl)
    | zr ht hx =>
      exact use 16 _ rfl ht hx dL (by
        simp only [NClause.ground, List.map_cons, List.map_nil, NLit.ground, groundTerm_ntRn,
          groundTerm_ntH]
        simp only [Grounding.groundTerm, g3]; rfl)
    | rr ht ht' hx =>
      exact use 17 _ rfl ht hx ht' (by
        simp only [NClause.ground, List.map_cons, List.map_nil, NLit.ground, groundTerm_ntRn,
          groundTerm_ntH]
        simp only [Grounding.groundTerm, g3]; rfl)
    | rs ht ht' hx =>
      exact use 18 _ rfl ht hx ht' (by
        simp only [NClause.ground, List.map_cons, List.map_nil, NLit.ground, groundTerm_ntRn,
          groundTerm_ntSt, groundTerm_ntH]
        simp only [Grounding.groundTerm, g3]; rfl)
    | zs ht hx =>
      exact use 19 _ rfl ht hx dL (by
        simp only [NClause.ground, List.map_cons, List.map_nil, NLit.ground, groundTerm_ntRn,
          groundTerm_ntSt, groundTerm_ntH]
        simp only [Grounding.groundTerm, g3]; rfl)

/-- **Data-sorted redundancy of a non-ground inference with selection**: every `Data`-grounding
whose instantiated premises are `Data`-instances and form a ground `SelInference` yields a
redundant inference over `groundDataInstances N`. -/
def RedundantDataNSelInference (SelG : Selection T) (N : Set (NClause sig))
    (side : Option (NClause sig)) (main : NClause sig) (μ : Subst sig) (concl : NClause sig) : Prop :=
  ∀ ν : Grounding sig,
    (∀ D ∈ side, NClause.ground ν (D.subst μ) ∈ groundDataInstances N) →
    NClause.ground ν (main.subst μ) ∈ groundDataInstances N →
    SelInference SelG (side.map fun D => NClause.ground ν (D.subst μ))
      (NClause.ground ν (main.subst μ)) (NClause.ground ν concl) →
    RedundantInference (groundDataInstances N) (NClause.ground ν (main.subst μ)) (NClause.ground ν concl)

/-- **Sorted (`Data`) non-ground saturation with selection**: matches first-order TPTP where `sep`
is a predicate symbol rather than a function symbol, so variables only take `Data` values. -/
def DataNSelSaturated (ord : StableOrder sig) (Sel : NSel sig) (SelG : Selection T)
    (N : Set (NClause sig)) : Prop :=
  ∀ side main μ concl sel, NSelInference ord side main μ concl sel → SelCopies Sel N side main sel →
    RedundantDataNSelInference SelG N side main μ concl

/-- **Selection agreement on `outNClauses S`**: every `Data`-ground instance of `C ∈ outNClauses S`
selects under `effectiveSel S` the exact ground instance of `clockedNSel.sel C` — with zero ties
and zero `Classical.choose`. -/
theorem effectiveSel_agrees_clockedNSel {S : System} (hne : S.out0 ≠ S.out1)
    {C : NClause sig} (hC : C ∈ outNClauses S)
    {θ : Grounding sig} (hθ : ∀ v, Data (θ v)) :
    (effectiveSel S).sel (NClause.ground θ C) = (clockedNSel.sel C).map (NLit.ground θ) :=
  effectiveSel_of_out hne (out_of_outNClauses S hC hθ)

/-- **`Data`-sorted non-ground saturation for all checked systems**:
For every `S` passing `S.check M = true` (including every instance of `queryGate` and `restartSystem`) and every
`StableOrder sig`, `outNClauses S` is non-ground saturated with selection `clockedNSel` and
computable induced selection `effectiveSel S` over `Data`-ground instances. -/
theorem outNClauses_dataNSelSaturated {S : System} {M : ℕ} (hS : S.check M = true)
    (ord : StableOrder sig) :
    DataNSelSaturated ord clockedNSel (effectiveSel S) {C | C ∈ outNClauses S} := by
  intro side main μ concl sel _ _ ν hside hmain hinf
  rw [groundDataInstances_outNClauses S] at hside hmain ⊢
  have hsat := effectiveSel_saturated (Clauses.orthogonal_of_check hS)
  exact hsat _ _ _ hinf (fun D hD => by
    obtain ⟨D', hD', rfl⟩ := Option.mem_map.mp hD
    exact hside D' hD') hmain

/-- Every positive literal `l ≈ r` (`r ≤ l`) in a `Data`-instance of `N` preserves `Data`:
`Data l → Data r`. Under this condition, a variable-overlap rewrite inside a `Data`-grounding
produces another `Data`-grounding. -/
def DataPosClosed (N : Set (NClause sig)) : Prop :=
  ∀ D ∈ groundDataInstances N, ∀ l r (h : r ≤ l), Lit.pos l r h ∈ D → Data l → Data r

private theorem data_of_pos_eq_eqn {l r a b : T} {h : r ≤ l} (heq : Lit.pos l r h = eqn a b)
    (ha : Data a) (hb : Data b) : Data r := by
  have h1 : r = min a b := by
    have := congrArg Lit.rhs heq
    simpa [Lit.pos, eqn, Lit.make] using this
  rw [h1]
  rcases min_choice a b with hmin | hmin <;> rw [hmin]
  · exact ha
  · exact hb

theorem outNClauses_dataPosClosed (S : System) :
    DataPosClosed {C | C ∈ outNClauses S} := by
  intro D hD l r hle hmem hdl
  rw [groundDataInstances_outNClauses S] at hD
  obtain ⟨s, hout⟩ := hD
  have hneg : ∀ a b, Lit.pos l r hle ≠ ne a b := fun a b h => by
    have := congrArg Lit.negative h
    simp [Lit.pos, ne] at this
  have dZ : Data Z := by show Con.z ≠ Con.tt; decide
  have dH0 : Data h0 := by show Con.h0 ≠ Con.tt; decide
  have dH1 : Data h1 := by show Con.h1 ≠ Con.tt; decide
  cases hout with
  | unit hu =>
    have heq := Multiset.mem_singleton.mp hmem
    cases hu with
    | runz hx => exact data_of_pos_eq_eqn heq (data_Rn.mpr ⟨dZ, hx⟩) hx
    | runs ht hx => exact data_of_pos_eq_eqn heq (data_Rn.mpr ⟨data_Sc.mpr ht, hx⟩) (data_Rn.mpr ⟨ht, data_St.mpr hx⟩)
    | c0 => exact data_of_pos_eq_eqn heq dH0 (data_H S.out0)
    | c1 => exact data_of_pos_eq_eqn heq dH1 (data_H S.out1)
    | st0 => exact data_of_pos_eq_eqn heq (data_St.mpr (data_H S.out0)) (data_H S.out0)
    | st1 => exact data_of_pos_eq_eqn heq (data_St.mpr (data_H S.out1)) (data_H S.out1)
    | rn0 ht => exact data_of_pos_eq_eqn heq (data_Rn.mpr ⟨ht, data_H S.out0⟩) (data_H S.out0)
    | rn1 ht => exact data_of_pos_eq_eqn heq (data_Rn.mpr ⟨ht, data_H S.out1⟩) (data_H S.out1)
    | mach _ hθ => exact data_of_pos_eq_eqn heq (data_St.mpr (data_pat hθ _)) (data_pat hθ _)
  | @sep t x _ _ =>
    rcases Multiset.mem_cons.mp hmem with h1 | h2
    · have hl : l = Sp x := by
        have hTt : Tt ≤ Sp x := (const_lt_app (by decide)).le
        have := congrArg Lit.lhs h1
        simpa [Lit.pos, eqn, Lit.make_lhs, max_eq_left hTt] using this
      exact absurd (hl ▸ hdl) (not_data_Sp x)
    · exact absurd (Multiset.mem_singleton.mp h2) (hneg _ _)
  | dist | distH | nsepOut =>
    exact absurd (Multiset.mem_singleton.mp hmem) (hneg _ _)
  | nsep | nsepH | nsepZ | nsepS | zr | rr | rs | zs =>
    rcases Multiset.mem_cons.mp hmem with h1 | h2
    · exact absurd h1 (hneg _ _)
    · exact absurd (Multiset.mem_singleton.mp h2) (hneg _ _)

/-- **Sorted variable-overlap redundancy**: if a ground superposition hits at or below a variable
of a `Data`-grounding `θ` and `N` is `DataPosClosed`, the updated grounding `θ'` stays in `Data`,
so the inference is redundant over `groundDataInstances N`. -/
private theorem overlap_redundant_data {N : Set (NClause sig)} (hPos : DataPosClosed N)
    {θ : Grounding sig} (dθ : ∀ v, Data (θ v)) {Dc Cc : NClause sig} {E : Clause T}
    (overlap : AtVariable θ Dc Cc E)
    (sideIn : NClause.ground θ Dc ∈ groundDataInstances N)
    (instances : ∀ θ' : Grounding sig, (∀ v, Data (θ' v)) → NClause.ground θ' Cc ∈ groundDataInstances N) :
    RedundantInference (groundDataInstances N) (NClause.ground θ Cc) E := by
  classical
  obtain ⟨l, r, D, s, t, L, M, c', x, d, decreasing, sideEq, rfl, choice, sideBelow, atVar, atX, rfl⟩ :=
    overlap
  have hdl : Data l := data_fill d l (atX ▸ dθ x)
  have hdr : Data r := hPos _ sideIn l r decreasing.le
    (by rw [← sideEq, ← Lit.make_false_eq_pos decreasing.le]; exact Multiset.mem_cons_self _ _) hdl
  have hd_fill_r : Data (d.fill r) := data_refill d (atX ▸ dθ x) hdr
  let θ' : Grounding sig := fun v => if v = x then d.fill r else θ v
  have dθ' : ∀ v, Data (θ' v) := fun v => by
    dsimp only [θ']
    split
    · exact hd_fill_r
    · exact dθ v
  have smaller : d.fill r < θ x := by rw [atX]; exact d.fill_lt_fill decreasing
  have atX' : θ' x = d.fill r := by simp [θ']
  have offX : ∀ v, v ≠ x → θ' v = θ v := fun v h => by simp [θ', h]
  have le : ∀ v, θ' v ≤ θ v := fun v => by
    by_cases h : v = x
    · rw [h, atX']; exact smaller.le
    · rw [offX v h]
  have ltx : θ' x < θ x := by rw [atX']; exact smaller
  have groundMain : ∀ ρ : Grounding sig,
      NClause.ground ρ (s ++ M :: t) = L.ground ρ ::ₘ NClause.ground ρ (s ++ t) :=
    fun ρ => by rw [NClause.ground_middle, NLit.ground_of_choice choice]
  have Lmem : L.ground θ ∈ NClause.ground θ (s ++ M :: t) := by
    rw [groundMain]; exact Multiset.mem_cons_self _ _
  have sideLower : ClauseLT (NClause.ground θ Dc) (NClause.ground θ (s ++ M :: t)) :=
    dm_of_all_below _ _ (fun zero => by rw [zero] at Lmem; exact Multiset.notMem_zero _ Lmem)
      fun K member => ⟨L.ground θ, Lmem, sideBelow K member⟩
  have Llt : M.ground θ' < M.ground θ := by
    rw [← NLit.ground_of_choice choice, ← NLit.ground_of_choice choice]
    exact Lit.make_lt_make L.negative (groundTerm_lt_of_occurs le ltx (atVar ▸ occurs_fill_var x c'))
      (groundTerm_le_of_le le L.rhs)
  have mainLower : ClauseLT (NClause.ground θ' (s ++ M :: t)) (NClause.ground θ (s ++ M :: t)) :=
    clauseLT_map ((s ++ M :: t : List (NLit sig)) : Multiset (NLit sig)) (NLit.ground θ') (NLit.ground θ)
      (fun K _ => Lit.make_le_make K.negative (groundTerm_le_of_le le K.lhs) (groundTerm_le_of_le le K.rhs))
      (Multiset.mem_coe.mpr (List.mem_append_right _ List.mem_cons_self)) Llt
  intro I hyps
  have sideHolds := hyps _ ⟨sideIn, sideLower⟩
  have mainHolds := hyps _ ⟨instances θ' dθ', mainLower⟩
  have symm : ∀ a b, I.rel a b → I.rel b a := fun _ _ h => I.equivalence.symm h
  rw [← sideEq] at sideHolds
  rcases models_cons.mp sideHolds with rule | inD
  · have rel_lr : I.rel l r := by simpa using (Lit.holds_make symm false l r).mp rule
    have each : ∀ v, I.rel (θ' v) (θ v) := fun v => by
      by_cases h : v = x
      · rw [h, atX', atX]
        exact symm _ _ (I.compatible d rel_lr)
      · rw [offX v h]
        exact I.equivalence.refl _
    rw [groundMain θ'] at mainHolds
    rcases models_cons.mp mainHolds with lit | rest
    · have lhsθ : θ.groundTerm L.lhs = (groundCtx θ c').fill (d.fill l) := by
        rw [atVar, groundTerm_fill]
        exact congrArg (groundCtx θ c').fill atX
      have ha : I.rel (θ'.groundTerm L.lhs) ((groundCtx θ c').fill (d.fill r)) := by
        refine I.equivalence.trans (groundTerm_congr I each L.lhs) ?_
        rw [lhsθ]
        exact I.compatible (groundCtx θ c') (I.compatible d rel_lr)
      exact models_cons.mpr (Or.inl ((Lit.holds_make_congr I L.negative ha
        (groundTerm_congr I each L.rhs)).mp lit))
    · obtain ⟨K, memK, holdsK⟩ := rest
      obtain ⟨K', memK', rfl⟩ := NClause.exists_of_mem_ground memK
      exact models_cons.mpr (Or.inr (models_add.mpr (Or.inr
        ⟨K'.ground θ, NClause.mem_ground memK', (NLit.holds_ground_iff I each K').mp holdsK⟩)))
  · exact models_cons.mpr (Or.inr (models_add.mpr (Or.inl inD)))

/-- **Converse lifting for `DataNSelSaturated`**: for any `DataPosClosed` non-ground set `N` whose
computable ground selection `SelG` agrees with `Sel` on all `Data`-instances, `DataNSelSaturated`
lifts back to ground `SelSaturated SelG (groundDataInstances N)`. -/
theorem DataNSelSaturated.selSaturated (ord : GroundedOrder sig) (supply : VariableSupply sig)
    (Sel : NSel sig) (SelG : Selection T) {N : Set (NClause sig)}
    (hPos : DataPosClosed N)
    (hagrees : ∀ C ∈ N, ∀ θ : Grounding sig, (∀ v, Data (θ v)) →
      SelG.sel (NClause.ground θ C) = (Sel.sel C).map (NLit.ground θ))
    (hsat : DataNSelSaturated ord.toStableOrder Sel SelG N) :
    SelSaturated SelG (groundDataInstances N) := by
  intro side main concl inference sides mainIn
  obtain ⟨C, CN, θC, dC, hC⟩ := mainIn
  have selC : SelG.sel main = (Sel.sel C).map (NLit.ground θC) := hC ▸ hagrees C CN θC dC
  have dL : Data L := by show Con.l ≠ Con.tt; decide
  have mkData : ∀ (π₁ π₂ : ℕ → ℕ) (inj₁ : Function.Injective π₁) (inj₂ : Function.Injective π₂)
      (apart : ∀ v w, π₁ v ≠ π₂ w) (θ₁ θ₂ : Grounding sig),
      (∀ v, Data (θ₁ v)) → (∀ v, Data (θ₂ v)) →
      ∃ θ : Grounding sig, (∀ v, Data (θ v)) ∧ (∀ v, θ (π₁ v) = θ₁ v) ∧ (∀ v, θ (π₂ v) = θ₂ v) := by
    classical
    intro π₁ π₂ inj₁ inj₂ apart θ₁ θ₂ d₁ d₂
    refine ⟨fun x => if h1 : ∃ v, π₁ v = x then θ₁ h1.choose
      else if h2 : ∃ w, π₂ w = x then θ₂ h2.choose else L, fun x => ?_, fun v => ?_, fun w => ?_⟩
    · dsimp only
      split; · exact d₁ _
      · split; · exact d₂ _
        · exact dL
    · have h1 : ∃ v', π₁ v' = π₁ v := ⟨v, rfl⟩
      simp only [h1, ↓reduceDIte]
      rw [inj₁ h1.choose_spec]
    · have h1 : ¬ ∃ v, π₁ v = π₂ w := fun ⟨v, hv⟩ => apart v w hv
      have h2 : ∃ w', π₂ w' = π₂ w := ⟨w, rfl⟩
      simp only [h1, h2, ↓reduceDIte]
      rw [inj₂ h2.choose_spec]
  -- Binary unselected case:
  have binary : ∀ {D₀ : Clause T}, side = some D₀ → Inference side main concl →
      SelG.sel D₀ = none → SelG.sel main = none →
      SelInference SelG side main concl → RedundantInference (groundDataInstances N) main concl := by
    intro D₀ hside plain sideFree mainFree selInf
    obtain ⟨D, DN, θD, dD, hD⟩ := sides D₀ (by rw [hside]; rfl)
    have selD : SelG.sel D₀ = (Sel.sel D).map (NLit.ground θD) := hD ▸ hagrees D DN θD dD
    have hSelD : Sel.sel D = none := by rw [sideFree] at selD; exact Option.map_eq_none_iff.mp selD.symm
    have hSelC : Sel.sel C = none := by rw [mainFree] at selC; exact Option.map_eq_none_iff.mp selC.symm
    obtain ⟨π₁, π₂, inj₁, inj₂, apart⟩ := supply
    obtain ⟨θ, dθ, onD, onC⟩ := mkData π₁ π₂ inj₁ inj₂ apart θD θC dD dC
    have groundD : NClause.ground θ (D.rename π₁) = D₀ := (ground_rename_clause θ θD π₁ onD D).trans hD
    have groundC : NClause.ground θ (C.rename π₂) = main := (ground_rename_clause θ θC π₂ onC C).trans hC
    have hD_or_ov : Nonempty (SupLift ord.toStableOrder θ (D.rename π₁) (C.rename π₂) concl) ∨
        AtVariable θ (D.rename π₁) (C.rename π₂) concl := by
      cases plain with
      | @posSup l r D' Cg L c decreasing sideMax positive larger strict mainMax smaller =>
        exact lift_posSup ord θ D' Cg L c decreasing sideMax positive larger strict mainMax smaller
          (Option.some.inj (hside.trans (congrArg some groundD.symm))) groundC.symm
      | @negSup l r D' Cg L c decreasing sideMax negative larger strict mainMax =>
        exact lift_negSup ord θ D' Cg L c decreasing sideMax negative larger strict mainMax
          (Option.some.inj (hside.trans (congrArg some groundD.symm))) groundC.symm
      | eqRes => cases hside
      | eqFact => cases hside
    rcases hD_or_ov with lifts | overlap
    · refine lifts.elim fun lift => ?_
      have ι := NSelInference.sup lift.D' lift.C' lift.L lift.c lift.u lift.l lift.r lift.μ false lift.at_position
        lift.principal (supCondSel_of_supConditions ord.toStableOrder false lift.conditions)
      have copies : SelCopies Sel N (some (posLit lift.l lift.r :: lift.D')) (lift.L :: lift.C') false :=
        ⟨C, CN, π₂, inj₂, lift.main_reorient, fun h => absurd h (by decide), fun _ => hSelC,
          fun X member => by
            rw [Option.mem_def, Option.some.injEq] at member; subst member
            exact ⟨D, DN, π₁, inj₁, apart, lift.side_reorient, hSelD⟩⟩
      have sideSame : NClause.ground lift.ν (NClause.subst lift.μ (posLit lift.l lift.r :: lift.D')) = D₀ := by
        rw [NClause.ground_subst, lift.factors, lift.side_reorient.ground θ, groundD]
      have mainSame : NClause.ground lift.ν (NClause.subst lift.μ (lift.L :: lift.C')) = main := by
        rw [NClause.ground_subst, lift.factors, lift.main_reorient.ground θ, groundC]
      have conclSame : NClause.ground lift.ν ((supConclusion lift.c lift.r lift.D' lift.L lift.C').subst lift.μ) = concl := by
        rw [NClause.ground_subst, lift.factors]; exact lift.conclusion
      have red := hsat _ _ _ _ _ ι copies lift.ν
        (fun X hX => by
          rw [Option.mem_def, Option.some.injEq] at hX; subst hX
          rw [sideSame]; exact ⟨D, DN, θD, dD, hD⟩)
        (by rw [mainSame]; exact ⟨C, CN, θC, dC, hC⟩)
        (by
          show SelInference _ (some (NClause.ground lift.ν (NClause.subst lift.μ (posLit lift.l lift.r :: lift.D')))) _ _
          rw [sideSame, mainSame, conclSame, ← hside]; exact selInf)
      rwa [mainSame, conclSame] at red
    · have red := overlap_redundant_data hPos dθ overlap
        (by rw [groundD]; exact sides D₀ (by rw [hside]; rfl))
        (fun θ' dθ' => by
          rw [NClause.ground_rename]
          exact ⟨C, CN, fun v => θ' (π₂ v), fun v => dθ' (π₂ v), rfl⟩)
      rwa [groundC] at red
  -- Unary unselected case:
  have unary : side = none → Inference side main concl → SelG.sel main = none →
      SelInference SelG side main concl → RedundantInference (groundDataInstances N) main concl := by
    intro hside plain mainFree selInf
    have hSelC : Sel.sel C = none := by rw [mainFree] at selC; exact Option.map_eq_none_iff.mp selC.symm
    rcases lift_unary ord θC plain hside hC.symm with lifts | lifts
    · refine lifts.elim fun lift => ?_
      have ι := NSelInference.eqRes (ord := ord.toStableOrder) lift.L lift.C' lift.μ false lift.principal
        lift.conditions.1 fun _ => lift.conditions.2
      have copies : SelCopies Sel N none (lift.L :: lift.C') false :=
        ⟨C, CN, id, Function.injective_id, by rw [NClause.rename_id]; exact lift.main_reorient,
          fun h => absurd h (by decide), fun _ => hSelC, fun _ h => by cases h⟩
      have mainSame : NClause.ground lift.ν (NClause.subst lift.μ (lift.L :: lift.C')) = main := by
        rw [NClause.ground_subst, lift.factors]
        exact (lift.main_reorient.ground θC).trans hC
      have conclSame : NClause.ground lift.ν (lift.C'.subst lift.μ) = concl := by
        rw [NClause.ground_subst, lift.factors]; exact lift.conclusion
      have red := hsat _ _ _ _ _ ι copies lift.ν (fun _ h => by cases h)
        (by rw [mainSame]; exact ⟨C, CN, θC, dC, hC⟩)
        (by
          show SelInference _ none _ _
          rw [mainSame, conclSame, ← hside]; exact selInf)
      rwa [mainSame, conclSame] at red
    · refine lifts.elim fun lift => ?_
      have ι := NSelInference.eqFact (ord := ord.toStableOrder) lift.L lift.L' lift.C' lift.μ lift.principal
        lift.conditions
      have copies : SelCopies Sel N none (lift.L :: lift.L' :: lift.C') false :=
        ⟨C, CN, id, Function.injective_id, by rw [NClause.rename_id]; exact lift.main_reorient,
          fun h => absurd h (by decide), fun _ => hSelC, fun _ h => by cases h⟩
      have mainSame : NClause.ground lift.ν (NClause.subst lift.μ (lift.L :: lift.L' :: lift.C')) = main := by
        rw [NClause.ground_subst, lift.factors]
        exact (lift.main_reorient.ground θC).trans hC
      have conclSame : NClause.ground lift.ν ((eqFactConclusion lift.L lift.L' lift.C').subst lift.μ) = concl := by
        rw [NClause.ground_subst, lift.factors]; exact lift.conclusion
      have red := hsat _ _ _ _ _ ι copies lift.ν (fun _ h => by cases h)
        (by rw [mainSame]; exact ⟨C, CN, θC, dC, hC⟩)
        (by
          show SelInference _ none _ _
          rw [mainSame, conclSame, ← hside]; exact selInf)
      rwa [mainSame, conclSame] at red
  cases inference with
  | @posSup l r D₀ Cg L c decreasing sideFree sideMax positive larger strict mainFree mainMax smaller =>
    exact binary rfl (.posSup D₀ Cg L c decreasing sideMax positive larger strict mainMax smaller) sideFree mainFree
      (.posSup D₀ Cg L c decreasing sideFree sideMax positive larger strict mainFree mainMax smaller)
  | eqFact Cg L L' positive positive' same strict mainFree mainMax =>
    exact unary rfl (.eqFact Cg L L' positive positive' same strict mainMax) mainFree
      (.eqFact Cg L L' positive positive' same strict mainFree mainMax)
  | @negSup l r D₀ Cg L c decreasing sideFree sideMax negative larger strict eligible =>
    rcases eligible with picked | ⟨mainFree, mainMax⟩
    · rw [picked] at selC
      obtain ⟨K, hK, groundK⟩ := Option.map_eq_some_iff.mp selC.symm
      obtain ⟨D, DN, θD, dD, hD⟩ := sides _ rfl
      have selD : SelG.sel (Lit.pos l r decreasing.le ::ₘ D₀) = (Sel.sel D).map (NLit.ground θD) :=
        hD ▸ hagrees D DN θD dD
      have hSelD : Sel.sel D = none := by rw [sideFree] at selD; exact Option.map_eq_none_iff.mp selD.symm
      obtain ⟨π₁, π₂, inj₁, inj₂, apart⟩ := supply
      obtain ⟨θ, dθ, onD, onC⟩ := mkData π₁ π₂ inj₁ inj₂ apart θD θC dD dC
      have groundD : NClause.ground θ (D.rename π₁) = Lit.pos l r decreasing.le ::ₘ D₀ :=
        (ground_rename_clause θ θD π₁ onD D).trans hD
      have groundC : NClause.ground θ (C.rename π₂) = L ::ₘ Cg := (ground_rename_clause θ θC π₂ onC C).trans hC
      obtain ⟨s, t, split⟩ := List.append_of_mem (rename_selected (π := π₂) (Sel.mem hK))
      have groundK' : (K.subst fun v => .var (π₂ v)).ground θ = L := (ground_rename_lit θ θC π₂ onC K).trans groundK
      have rest : NClause.ground θ (s ++ t) = Cg := by
        have := groundC
        rw [split, NClause.ground_middle, groundK'] at this
        exact (Multiset.cons_inj_right L).mp this
      have smaller : Lit.pos l r decreasing.le < L :=
        Lit.pos_lt_of_negative negative ((c.le_fill l).trans_eq larger.symm)
      have single : L ::ₘ (0 : Clause T) = NClause.ground θ [K.subst fun v => .var (π₂ v)] := by
        rw [NClause.ground_cons, groundK', NClause.ground_nil]
      rcases lift_sup_core ord θ (C := 0) decreasing sideMax larger strict smaller
          (fun _ M member => absurd member (Multiset.notMem_zero M))
          (fun positive => absurd (negative.symm.trans positive) (by decide)) groundD.symm single with lifts | overlap
      · refine lifts.elim fun lift => ?_
        obtain ⟨L₁, hL₁, choice⟩ := reorient_single lift.main_reorient
        have hLsame : lift.L = L₁ := (List.cons.inj hL₁).1
        have hCnil : lift.C' = [] := (List.cons.inj hL₁).2
        have negL : lift.L.negative = true := by
          rw [hLsame]
          rcases choice with h | h <;> rw [h] <;> simpa [NLit.subst, NLit.flip] using Sel.negative hK
        have conditions : supConditions ord.toStableOrder lift.u lift.l lift.r lift.D' lift.L [] lift.μ := by
          have := lift.conditions; rwa [hCnil] at this
        have ι := NSelInference.sup lift.D' (s ++ t) lift.L lift.c lift.u lift.l lift.r lift.μ true lift.at_position
          lift.principal (supCondSel_of_single ord.toStableOrder (s ++ t) conditions negL)
        have copies : SelCopies Sel N (some (posLit lift.l lift.r :: lift.D')) (lift.L :: (s ++ t)) true :=
          ⟨C, CN, π₂, inj₂, by rw [split]; exact Reorient.middle (hLsame ▸ choice) s t,
            fun _ => ⟨K, hK, lift.L, s ++ t, rfl, hLsame ▸ choice⟩, fun h => absurd h (by decide),
            fun X member => by
              rw [Option.mem_def, Option.some.injEq] at member; subst member
              exact ⟨D, DN, π₁, inj₁, apart, lift.side_reorient, hSelD⟩⟩
        have groundL : lift.L.ground θ = L := by
          rw [hLsame]; exact (NLit.ground_of_choice choice).trans groundK'
        have sideSame : NClause.ground lift.ν (NClause.subst lift.μ (posLit lift.l lift.r :: lift.D')) =
            Lit.pos l r decreasing.le ::ₘ D₀ := by
          rw [NClause.ground_subst, lift.factors, lift.side_reorient.ground θ, groundD]
        have mainSame : NClause.ground lift.ν (NClause.subst lift.μ (lift.L :: (s ++ t))) = L ::ₘ Cg := by
          rw [NClause.ground_subst, lift.factors, NClause.ground_cons, groundL, rest]
        have conclSingle : NClause.ground θ (supConclusion lift.c lift.r lift.D' lift.L []) =
            Lit.make L.negative (c.fill r) L.rhs ::ₘ (D₀ + 0) := by
          have := lift.conclusion; rwa [hCnil] at this
        have conclSame : NClause.ground lift.ν ((supConclusion lift.c lift.r lift.D' lift.L (s ++ t)).subst lift.μ) =
            Lit.make true (c.fill r) L.rhs ::ₘ (D₀ + Cg) := by
          rw [NClause.ground_subst, lift.factors, ground_supConclusion, conclSingle, rest, negative, add_zero,
            Multiset.cons_add]
        have red := hsat _ _ _ _ _ ι copies lift.ν
          (fun X hX => by
            rw [Option.mem_def, Option.some.injEq] at hX; subst hX
            rw [sideSame]; exact ⟨D, DN, θD, dD, hD⟩)
          (by rw [mainSame]; exact ⟨C, CN, θC, dC, hC⟩)
          (by
            show SelInference _ (some (NClause.ground lift.ν (NClause.subst lift.μ (posLit lift.l lift.r :: lift.D')))) _ _
            rw [sideSame, mainSame, conclSame]
            exact .negSup D₀ Cg L c decreasing sideFree sideMax negative larger strict (Or.inl picked))
        rwa [mainSame, conclSame] at red
      · obtain ⟨l', r', D', s₀, t₀, Lv, M, c', x, d, dec', sideEq', single', choice', below, atVar, atX, concl'⟩ :=
          overlap
        have hs₀ : s₀ = [] := by
          rcases s₀ with _ | ⟨a, s₀⟩
          · rfl
          · simp at single'
        subst hs₀
        have hM : [K.subst fun v => .var (π₂ v)] = [M] ++ t₀ := single'
        obtain ⟨hKM, ht₀⟩ := List.cons.inj hM
        subst ht₀
        have full : AtVariable θ (D.rename π₁) (C.rename π₂)
            (Lit.make Lv.negative ((groundCtx θ c').fill (d.fill r')) (θ.groundTerm Lv.rhs) ::ₘ (D' + Cg)) :=
          ⟨l', r', D', s, t, Lv, M, c', x, d, dec', sideEq', by rw [split, hKM], choice', below, atVar, atX, by
            rw [rest]⟩
        have hE : Lit.make true (c.fill r) L.rhs ::ₘ (D₀ + Cg) =
            Lit.make Lv.negative ((groundCtx θ c').fill (d.fill r')) (θ.groundTerm Lv.rhs) ::ₘ (D' + Cg) := by
          have h1 := congrArg (· + Cg) concl'
          simp only [List.nil_append, NClause.ground_nil, add_zero, Multiset.cons_add] at h1
          rw [negative] at h1
          exact h1
        have red := overlap_redundant_data hPos dθ full (by rw [groundD]; exact sides _ rfl)
          (fun θ' dθ' => by
            rw [NClause.ground_rename]
            exact ⟨C, CN, fun v => θ' (π₂ v), fun v => dθ' (π₂ v), rfl⟩)
        rw [groundC, ← hE] at red
        exact red
    · exact binary rfl (.negSup D₀ Cg L c decreasing sideMax negative larger strict mainMax) sideFree mainFree
        (.negSup D₀ Cg L c decreasing sideFree sideMax negative larger strict (Or.inr ⟨mainFree, mainMax⟩))
  | eqRes _ L negative trivial eligible =>
    rcases eligible with picked | ⟨mainFree, mainMax⟩
    · rw [picked] at selC
      obtain ⟨K, hK, groundK⟩ := Option.map_eq_some_iff.mp selC.symm
      obtain ⟨s, t, split⟩ := List.append_of_mem (Sel.mem hK)
      have rest : NClause.ground θC (s ++ t) = concl := by
        have := hC
        rw [split, NClause.ground_middle, groundK] at this
        exact (Multiset.cons_inj_right L).mp this
      have single : L ::ₘ (0 : Clause T) = NClause.ground θC [K] := by
        rw [NClause.ground_cons, groundK, NClause.ground_nil]
      obtain ⟨lift⟩ := lift_eqRes ord θC (0 : Clause T) L negative trivial
        (fun M member => absurd member (Multiset.notMem_zero M)) single
      obtain ⟨L₁, hL₁, choice⟩ := reorient_single lift.main_reorient
      have hLsame : lift.L = L₁ := (List.cons.inj hL₁).1
      have negL : lift.L.negative = true := by
        rw [hLsame]
        rcases choice with h | h <;> rw [h] <;> simpa [NLit.flip] using Sel.negative hK
      have ι := NSelInference.eqRes (ord := ord.toStableOrder) lift.L (s ++ t) lift.μ true lift.principal negL
        fun h => absurd h (by decide)
      have copies : SelCopies Sel N none (lift.L :: (s ++ t)) true :=
        ⟨C, CN, id, Function.injective_id, by rw [NClause.rename_id, split]; exact Reorient.middle (hLsame ▸ choice) s t,
          fun _ => ⟨K, hK, lift.L, s ++ t, rfl, by rw [subst_rename_id]; exact hLsame ▸ choice⟩,
          fun h => absurd h (by decide), fun _ h => by cases h⟩
      have groundL : lift.L.ground θC = L := by
        rw [hLsame]; exact (NLit.ground_of_choice choice).trans groundK
      have mainSame : NClause.ground lift.ν (NClause.subst lift.μ (lift.L :: (s ++ t))) = L ::ₘ concl := by
        rw [NClause.ground_subst, lift.factors, NClause.ground_cons, groundL, rest]
      have conclSame : NClause.ground lift.ν (NClause.subst lift.μ (s ++ t)) = concl := by
        rw [NClause.ground_subst, lift.factors, rest]
      have red := hsat _ _ _ _ _ ι copies lift.ν (fun _ h => by cases h)
        (by rw [mainSame]; exact ⟨C, CN, θC, dC, hC⟩)
        (by
          show SelInference _ none _ _
          rw [mainSame, conclSame]
          exact .eqRes concl L negative trivial (Or.inl picked))
      rwa [mainSame, conclSame] at red
    · exact unary rfl (.eqRes concl L negative trivial mainMax) mainFree
        (.eqRes concl L negative trivial (Or.inr ⟨mainFree, mainMax⟩))

/-! ## Unsorted `Sp`-as-function non-ground non-saturation -/

/-- The 8-element congruence algebra on `GroundTerm sig`:
* `0`: `L`, `Z` (even data)
* `1`: `P L L` (odd data) and `Sc 0..5`
* `2`: `h0`, `H out0`
* `3`: `h1`, `H out1`
* `4`: `Tt` (truth constant and the counterexample `x₀ = Tt`)
* `5`: `St Tt`
* `6`: `Sp Tt` (and `Sp x` for `x ∉ {2, 5}`)
* `7`: `Sc (Sp Tt)` (and `Sc 7`) -/
def unsortP : Fin 8 → Fin 8 → Fin 8
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 0 | 0, _ => 1
  | 1, 0 => 2 | 1, 1 => 3 | 1, 2 => 2 | 1, 3 => 3 | 1, _ => 2
  | 2, _ => 2
  | 3, _ => 3
  | _, _ => 0

def unsortSt : Fin 8 → Fin 8
  | 4 => 5
  | x => x

def unsortSc : Fin 8 → Fin 8
  | 6 => 7
  | 7 => 7
  | _ => 1

def unsortRn : Fin 8 → Fin 8 → Fin 8
  | 0, x => x
  | 6, 2 => 2
  | 6, 3 => 3
  | 6, 5 => 2
  | 6, _ => 0
  | 7, 2 => 2
  | 7, 3 => 3
  | 7, 4 => 2
  | 7, 5 => 2
  | 7, _ => 0
  | _, x => unsortSt x

def unsortSp : Fin 8 → Fin 8
  | 2 => 4
  | 5 => 4
  | _ => 6

def evalUnsort : T → Fin 8
  | .const .l => 0
  | .const .z => 0
  | .const .h0 => 2
  | .const .h1 => 3
  | .const .tt => 4
  | .app .p args => unsortP (evalUnsort (args 0)) (evalUnsort (args 1))
  | .app .step args => unsortSt (evalUnsort (args 0))
  | .app .s args => unsortSc (evalUnsort (args 0))
  | .app .run args => unsortRn (evalUnsort (args 0)) (evalUnsort (args 1))
  | .app .sep args => unsortSp (evalUnsort (args 0))

theorem evalUnsort_P (a b : T) : evalUnsort (P a b) = unsortP (evalUnsort a) (evalUnsort b) := rfl
theorem evalUnsort_St (a : T) : evalUnsort (St a) = unsortSt (evalUnsort a) := rfl
theorem evalUnsort_Sc (a : T) : evalUnsort (Sc a) = unsortSc (evalUnsort a) := rfl
theorem evalUnsort_Rn (t x : T) : evalUnsort (Rn t x) = unsortRn (evalUnsort t) (evalUnsort x) := rfl
theorem evalUnsort_Sp (x : T) : evalUnsort (Sp x) = unsortSp (evalUnsort x) := rfl

def unsortCongruence : Congruence sig where
  rel a b := evalUnsort a = evalUnsort b
  equivalence := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  compatible := by
    intro c a b hab
    induction c with
    | hole => exact hab
    | app f args i inner ih =>
      cases f <;> simp only [Ctx.fill, evalUnsort]
      · fin_cases i <;> simp [Function.update, ih]
      · fin_cases i; simp [Function.update, ih]
      · fin_cases i <;> simp [Function.update, ih]
      · fin_cases i; simp [Function.update, ih]
      · fin_cases i; simp [Function.update, ih]

/-- `Tt` is the minimum ground term in the clocked LPO order. -/
theorem Tt_le_all (t : T) : Tt ≤ t := by
  cases t with
  | const c =>
    cases c with
    | tt => exact le_rfl
    | l => exact (const_lt_const (by decide)).le
    | h0 => exact (const_lt_const (by decide)).le
    | h1 => exact (const_lt_const (by decide)).le
    | z => exact (const_lt_const (by decide)).le
  | app f args =>
    cases f <;> exact (const_lt_app (by decide)).le

theorem Sp_le_of_le {a b : T} (h : a ≤ b) : Sp a ≤ Sp b := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · have := GroundSimplification.monotone (sig := sig) Fn.sep ![b] 0 a hlt
    rw [upd_one] at this
    exact this.le
  · exact le_rfl

theorem Sc_le_of_le {a b : T} (h : a ≤ b) : Sc a ≤ Sc b := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · have := GroundSimplification.monotone (sig := sig) Fn.s ![b] 0 a hlt
    rw [upd_one] at this
    exact this.le
  · exact le_rfl

theorem Rn_le_of_le {t t' x x' : T} (ht : t ≤ t') (hx : x ≤ x') : Rn t x ≤ Rn t' x' := by
  have h1 : Rn t x ≤ Rn t' x := by
    rcases lt_or_eq_of_le ht with h | rfl
    · exact (Rn_lt_left h x).le
    · exact le_rfl
  have h2 : Rn t' x ≤ Rn t' x' := by
    rcases lt_or_eq_of_le hx with h | rfl
    · exact (Rn_lt_right t' h).le
    · exact le_rfl
  exact h1.trans h2

/-- Any term evaluating to `6` is `≥ Sp Tt`, and any term evaluating to `7` is `≥ Sc (Sp Tt)`. -/
theorem unsort_lower_bounds (t : T) :
    (evalUnsort t = 6 → Sp Tt ≤ t) ∧ (evalUnsort t = 7 → Sc (Sp Tt) ≤ t) := by
  induction t with
  | const c =>
    cases c <;> simp [evalUnsort]
  | app f args ih =>
    cases f with
    | p =>
      have hp : ∀ a b : Fin 8, unsortP a b ≠ 6 ∧ unsortP a b ≠ 7 := by decide
      exact ⟨fun h => absurd h (hp _ _).1, fun h => absurd h (hp _ _).2⟩
    | step =>
      have hst : ∀ a : Fin 8, (unsortSt a = 6 → a = 6) ∧ (unsortSt a = 7 → a = 7) := by decide
      have hsub : args 0 < .app .step args := GroundSimplification.subterm (sig := sig) Fn.step args 0
      exact ⟨fun h => ((ih 0).1 ((hst _).1 h)).trans hsub.le,
             fun h => ((ih 0).2 ((hst _).2 h)).trans hsub.le⟩
    | s =>
      have hsc : ∀ a : Fin 8, unsortSc a ≠ 6 ∧ (unsortSc a = 7 → a = 6 ∨ a = 7) := by decide
      have hsub : args 0 < .app .s args := GroundSimplification.subterm (sig := sig) Fn.s args 0
      refine ⟨fun h => absurd h (hsc _).1, fun h => ?_⟩
      rcases (hsc _).2 h with h6 | h7
      · have hle := Sc_le_of_le ((ih 0).1 h6)
        have heq : Sc (args 0) = .app .s args := by
          unfold Sc; congr 1; funext i; fin_cases i; rfl
        rwa [heq] at hle
      · exact ((ih 0).2 h7).trans hsub.le
    | run =>
      have hrn : ∀ a b : Fin 8, (unsortRn a b = 6 → b = 6) ∧ (unsortRn a b = 7 → b = 7) := by decide
      have hsub : args 1 < .app .run args := GroundSimplification.subterm (sig := sig) Fn.run args 1
      exact ⟨fun h => ((ih 1).1 ((hrn _ _).1 h)).trans hsub.le,
             fun h => ((ih 1).2 ((hrn _ _).2 h)).trans hsub.le⟩
    | sep =>
      have hsp : ∀ a : Fin 8, unsortSp a ≠ 7 := by decide
      refine ⟨fun _ => ?_, fun h => absurd h (hsp _)⟩
      have hle := Sp_le_of_le (Tt_le_all (args 0))
      have heq : Sp (args 0) = .app .sep args := by
        unfold Sp; congr 1; funext i; fin_cases i; rfl
      rwa [heq] at hle

/-- In the 2-literal multiset order, if `L₂ < L₁`, `L₁ ≤ K₁`, and `L₂ ≤ K₂`, then
`¬ ClauseLT (K₁ ::ₘ K₂ ::ₘ 0) (L₁ ::ₘ L₂ ::ₘ 0)`. -/
private theorem not_clauseLT_pair_of_le {L₁ L₂ K₁ K₂ : Lit T}
    (hlt : L₂ < L₁) (h1 : L₁ ≤ K₁) (h2 : L₂ ≤ K₂) :
    ¬ ClauseLT (K₁ ::ₘ K₂ ::ₘ 0) (L₁ ::ₘ L₂ ::ₘ 0) := by
  intro hcl
  have hK1_le : K₁ ≤ L₁ := by
    obtain ⟨z, hz, hKz⟩ := dm_le hcl (Multiset.mem_cons_self K₁ _)
    rcases Multiset.mem_cons.mp hz with rfl | hz2
    · exact hKz
    · exact hKz.trans ((Multiset.mem_singleton.mp hz2) ▸ hlt.le)
  have hK1eq : K₁ = L₁ := le_antisymm hK1_le h1
  subst K₁
  obtain ⟨X, Y, Z, hZne, hG, hM, hdom⟩ := hcl
  have hZne' : Z ≠ 0 := by simpa [Multiset.empty_eq_zero] using hZne
  have hZsub : ∀ z ∈ Z, z = L₁ ∨ z = L₂ := fun z hz => by
    have hm : z ∈ (L₁ ::ₘ L₂ ::ₘ 0 : Clause T) := hM ▸ Multiset.mem_add.mpr (Or.inr hz)
    rcases Multiset.mem_cons.mp hm with rfl | hm2
    · exact Or.inl rfl
    · exact Or.inr (Multiset.mem_singleton.mp hm2)
  have hL1_not_Z : L₁ ∉ Z := by
    intro hL1Z
    have hcM : (L₁ ::ₘ L₂ ::ₘ 0 : Clause T).count L₁ = 1 := by
      simp [ne_of_gt hlt]
    have hcZ : 1 ≤ Z.count L₁ := Nat.succ_le_of_lt (Multiset.count_pos.mpr hL1Z)
    have hcX : X.count L₁ = 0 := by
      have := congrArg (Multiset.count L₁) hM
      rw [Multiset.count_add, hcM] at this
      omega
    have hL1Y : L₁ ∈ Y := by
      have hcG : 1 ≤ (L₁ ::ₘ K₂ ::ₘ 0 : Clause T).count L₁ :=
        Nat.succ_le_of_lt (Multiset.count_pos.mpr (Multiset.mem_cons_self _ _))
      have := congrArg (Multiset.count L₁) hG
      rw [Multiset.count_add, hcX, zero_add] at this
      exact Multiset.count_pos.mp (by omega)
    obtain ⟨z, hzZ, hltz⟩ := hdom L₁ hL1Y
    rcases hZsub z hzZ with rfl | rfl
    · exact lt_irrefl _ hltz
    · exact lt_asymm hlt hltz
  obtain ⟨z0, hz0⟩ := Multiset.exists_mem_of_ne_zero hZne'
  have hz0_eq : z0 = L₂ := (hZsub z0 hz0).resolve_left (fun h => hL1_not_Z (h ▸ hz0))
  have hL2Z : L₂ ∈ Z := hz0_eq ▸ hz0
  have hcM2 : (L₁ ::ₘ L₂ ::ₘ 0 : Clause T).count L₂ = 1 := by
    simp [ne_of_lt hlt]
  have hcX2 : X.count L₂ = 0 := by
    have hcZ2 : 1 ≤ Z.count L₂ := Nat.succ_le_of_lt (Multiset.count_pos.mpr hL2Z)
    have := congrArg (Multiset.count L₂) hM
    rw [Multiset.count_add, hcM2] at this
    omega
  have hZeq : Z = L₂ ::ₘ 0 := by
    ext a
    by_cases ha : a = L₂
    · subst a
      have := congrArg (Multiset.count L₂) hM
      rw [Multiset.count_add, hcM2, hcX2, zero_add] at this
      simpa using this.symm
    · have haZ : a ∉ Z := fun h => by
        rcases hZsub a h with rfl | rfl
        · exact hL1_not_Z h
        · exact ha rfl
      simp [Multiset.count_eq_zero.mpr haZ, ha]
  have hXeq : X = L₁ ::ₘ 0 := by
    rw [hZeq] at hM
    have hM' : L₂ ::ₘ X = L₂ ::ₘ (L₁ ::ₘ 0) := by
      rw [Multiset.add_cons, add_zero] at hM
      exact hM.symm.trans (Multiset.cons_swap _ _ _)
    exact (Multiset.cons_inj_right L₂).mp hM'
  have hYeq : Y = K₂ ::ₘ 0 := by
    rw [hXeq, Multiset.cons_add, zero_add] at hG
    exact (Multiset.cons_inj_right L₁).mp hG.symm
  have hK2Y : K₂ ∈ Y := by rw [hYeq]; exact Multiset.mem_cons_self _ _
  obtain ⟨z, hzZ, hltz⟩ := hdom K₂ hK2Y
  rw [hZeq] at hzZ
  have hzL2 : z = L₂ := Multiset.mem_singleton.mp hzZ
  rw [hzL2] at hltz
  exact not_lt_of_ge h2 hltz

/-- **Unsorted `Sp`-as-function non-ground non-saturation**:
For every `GroundedOrder sig` linked to the clocked LPO order, the unsorted ground-instance
calculus (`SelectionLifting.NSelSaturated`, where variables may be instantiated by `Sp`-containing
terms) is not satisfied by `outNClauses parity` with selection `clockedNSel`.

Witness: non-ground superposition of `run(s(T), C) = run(T, step(C))` into `sep(C) = tt ∨ h0 ≠ run(T, C)`,
evaluated at the unsorted grounding `T ↦ sep(tt), C ↦ tt`. -/
theorem outNClauses_not_unsorted_NSelSaturated (ord : GroundedOrder sig) :
    ¬ NSelSaturated ord.toStableOrder clockedNSel {C | C ∈ outNClauses parity} := by
  intro hsat
  -- Non-ground premises renamed apart via `πSide n = 2 * n` (even vars) and `πMain n = 2 * n + 1` (odd vars):
  let lSide : Term sig := ntRn (ntSc (.var 0)) (.var 2)
  let rSide : Term sig := ntRn (.var 0) (ntSt (.var 2))
  let sideC : NClause sig := [posLit lSide rSide]
  let mainL : NLit sig := nNe (ntRn (.var 1) (.var 3)) ntH0
  let mainR : NLit sig := nEq (ntSp (.var 3)) ntTt
  let mainC : NClause sig := [mainL, mainR]
  -- Unsorted grounding `θ0`: `0 ↦ Sp Tt`, `1 ↦ Sc (Sp Tt)`, `2 ↦ Tt`, `3 ↦ Tt`:
  let θ0 : Grounding sig := fun | 0 => Sp Tt | 1 => Sc (Sp Tt) | 2 => Tt | _ => Tt
  have hunif : θ0.groundTerm lSide = θ0.groundTerm mainL.lhs := by
    dsimp only [lSide, mainL]
    rw [groundTerm_ntRn, groundTerm_ntSc, groundTerm_ntRn]
    rfl
  obtain ⟨μ, hprin, νs, hfac⟩ := exists_mgu θ0 hunif
  let ν : Grounding sig := groundAfter θ0 νs
  have hνμ : groundAfter ν μ = θ0 := groundAfter_factors θ0 hfac
  -- Order facts at `θ0`:
  have hh0_lt_ScSp : h0 < Sc (Sp Tt) := const_lt_app (by decide)
  have hSp_lt_ScSp : Sp Tt < Sc (Sp Tt) := lt_Sc (Sp Tt)
  have hScSp_lt_Rn : Sc (Sp Tt) < Rn (Sc (Sp Tt)) Tt := lt_Rn_left _ _
  have hh0_lt_Rn : h0 < Rn (Sc (Sp Tt)) Tt := hh0_lt_ScSp.trans hScSp_lt_Rn
  have hSp_lt_Rn : Sp Tt < Rn (Sc (Sp Tt)) Tt := hSp_lt_ScSp.trans hScSp_lt_Rn
  have hTt_lt_Sp : Tt < Sp Tt := const_lt_app (by decide)
  have hruns_lt : Rn (Sp Tt) (St Tt) < Rn (Sc (Sp Tt)) Tt := runs_decreasing (Sp Tt) Tt
  have hMainLitLt : eqn (Sp Tt) Tt < ne h0 (Rn (Sc (Sp Tt)) Tt) := by
    apply Lit.lt_of_lhs_lt
    simp only [eqn, ne, Lit.make_lhs, max_eq_left hTt_lt_Sp.le, max_eq_right hh0_lt_Rn.le]
    exact hSp_lt_Rn
  -- Helper evaluations of `θ0.groundTerm`:
  have hgl : θ0.groundTerm lSide = Rn (Sc (Sp Tt)) Tt := by
    dsimp only [lSide]; rw [groundTerm_ntRn, groundTerm_ntSc]; rfl
  have hgr : θ0.groundTerm rSide = Rn (Sp Tt) (St Tt) := by
    dsimp only [rSide]; rw [groundTerm_ntRn, groundTerm_ntSt]; rfl
  have hgmL : θ0.groundTerm mainL.lhs = Rn (Sc (Sp Tt)) Tt := by
    dsimp only [mainL]; rw [groundTerm_ntRn]; rfl
  have hgmR : θ0.groundTerm mainL.rhs = h0 := rfl
  -- Check `supCondSel` at `μ` (every negation follows from the strict ground inequality at `θ0` via `ord`):
  have hcond : supCondSel ord.toStableOrder (ntRn (.var 1) (.var 3)) lSide rSide [] mainL [mainR] false μ := by
    refine ⟨(fun x h => by simp [ntRn] at h), ?_, ?_, (fun _ hm => by cases hm), ?_, (fun h => by cases h)⟩
    · intro hge
      rcases hge with hgt | heq
      · have hlt := ord.gt_ground ν _ _ hgt
        rw [groundTerm_applyTerm, groundTerm_applyTerm, hνμ, hgl, hgr] at hlt
        exact lt_asymm hruns_lt hlt
      · have hgt := congrArg ν.groundTerm heq
        rw [groundTerm_applyTerm, groundTerm_applyTerm, hνμ, hgl, hgr] at hgt
        exact ne_of_lt hruns_lt hgt
    · intro hge
      rcases hge with hgt | heq
      · have hlt := ord.gt_ground ν _ _ hgt
        rw [groundTerm_applyTerm, groundTerm_applyTerm, hνμ, hgmL, hgmR] at hlt
        exact lt_asymm hh0_lt_Rn hlt
      · have hgt := congrArg ν.groundTerm heq
        rw [groundTerm_applyTerm, groundTerm_applyTerm, hνμ, hgmL, hgmR] at hgt
        exact ne_of_lt hh0_lt_Rn hgt
    · intro _ _ M hM hgt
      have hMeq : M = mainR := List.mem_singleton.mp hM
      subst hMeq
      have hlt := ord.litGt_ground ν _ _ hgt
      rw [NLit.ground_subst, NLit.ground_subst, hνμ] at hlt
      have hL1 : mainL.ground θ0 = ne h0 (Rn (Sc (Sp Tt)) Tt) := by
        show Lit.make true (θ0.groundTerm mainL.lhs) (θ0.groundTerm mainL.rhs) = _
        rw [hgmL, hgmR]
        exact ne_comm' _ _
      have hR1 : mainR.ground θ0 = eqn (Sp Tt) Tt := by
        show Lit.make false (θ0.groundTerm (ntSp (.var 3))) (θ0.groundTerm ntTt) = _
        rw [groundTerm_ntSp]; rfl
      rw [hL1, hR1] at hlt
      exact lt_asymm hMainLitLt hlt
  -- Build the non-ground inference `NSelInference`:
  have hinfN : NSelInference ord.toStableOrder (some sideC) mainC μ
      ((supConclusion .hole rSide [] mainL [mainR]).subst μ) false :=
    NSelInference.sup [] [mainR] mainL .hole (ntRn (.var 1) (.var 3)) lSide rSide μ false rfl hprin hcond
  -- Build `SelCopies` with disjoint renamings `πSide n = 2 * n` and `πMain n = 2 * n + 1`:
  let πSide : ℕ → ℕ := fun n => 2 * n
  let πMain : ℕ → ℕ := fun n => 2 * n + 1
  have hπSide_inj : Function.Injective πSide := fun a b h => by dsimp only [πSide] at h; omega
  have hπMain_inj : Function.Injective πMain := fun a b h => by dsimp only [πMain] at h; omega
  have hapart : ∀ v w, πSide v ≠ πMain w := fun v w => by dsimp only [πSide, πMain]; omega
  let Csep : NClause sig := [nEq (ntSp nvC) ntTt, nNe ntH0 (ntRn nvT nvC)]
  let Cruns : NClause sig := [nEq (ntRn (ntSc nvT) nvC) (ntRn nvT (ntSt nvC))]
  have hCsep_mem : Csep ∈ outNClauses parity := by simp [outNClauses, Csep]
  have hCruns_mem : Cruns ∈ outNClauses parity := by simp [outNClauses, Cruns]
  have hMainReor : Reorient mainC (Csep.rename πMain) := by
    refine ⟨[nNe ntH0 (ntRn (.var 1) (.var 3)), mainR], ?_, ?_⟩
    · simp only [Csep, NClause.rename, NClause.subst, NLit.subst, Subst.applyTerm, ntSp, ntRn, ntH0, ntTt,
        nvT, nvC, πMain, mainR, List.map_cons, List.map_nil]
      have h1 : (fun i : Fin 1 => Subst.applyTerm (fun v => (Term.var (2 * v + 1) : Term sig))
          (![(Term.var 1 : Term sig)] i)) = ![(Term.var 3 : Term sig)] := by
        funext i; fin_cases i; rfl
      have h2 : (fun i : Fin 2 => Subst.applyTerm (fun v => (Term.var (2 * v + 1) : Term sig))
          (![(Term.var 0 : Term sig), (Term.var 1 : Term sig)] i)) = ![(Term.var 1 : Term sig), (Term.var 3 : Term sig)] := by
        funext i; fin_cases i <;> rfl
      rw [h1, h2]
      exact List.Perm.swap _ _ []
    · exact List.Forall₂.cons (Or.inr rfl) (List.Forall₂.cons (Or.inl rfl) List.Forall₂.nil)
  have hSideReor : Reorient sideC (Cruns.rename πSide) := by
    refine ⟨sideC, ?_, List.forall₂_same.mpr fun _ _ => Or.inl rfl⟩
    simp only [Cruns, sideC, posLit, lSide, rSide, NClause.rename, NClause.subst, NLit.subst, Subst.applyTerm,
      ntRn, ntSc, ntSt, nvT, nvC, πSide, List.map_cons, List.map_nil]
    have h3 : (fun i : Fin 2 => Subst.applyTerm (fun v => (Term.var (2 * v) : Term sig))
        (![Term.app Fn.s ![(Term.var 0 : Term sig)], (Term.var 1 : Term sig)] i)) =
        ![Term.app Fn.s ![(Term.var 0 : Term sig)], (Term.var 2 : Term sig)] := by
      funext i; fin_cases i
      · change Term.app (σ := sig) Fn.s _ = Term.app (σ := sig) Fn.s _
        congr 1; funext j; fin_cases j; rfl
      · rfl
    have h4 : (fun i : Fin 2 => Subst.applyTerm (fun v => (Term.var (2 * v) : Term sig))
        (![(Term.var 0 : Term sig), Term.app Fn.step ![(Term.var 1 : Term sig)]] i)) =
        ![(Term.var 0 : Term sig), Term.app Fn.step ![(Term.var 2 : Term sig)]] := by
      funext i; fin_cases i
      · rfl
      · change Term.app (σ := sig) Fn.step _ = Term.app (σ := sig) Fn.step _
        congr 1; funext j; fin_cases j; rfl
    rw [h3, h4]
  have hcopies : SelCopies clockedNSel {C | C ∈ outNClauses parity} (some sideC) mainC false :=
    ⟨Csep, hCsep_mem, πMain, hπMain_inj, hMainReor, fun h => absurd h (by decide), fun _ => rfl,
      fun X hX => by
        rw [Option.mem_def, Option.some.injEq] at hX; subst hX
        exact ⟨Cruns, hCruns_mem, πSide, hπSide_inj, hapart, hSideReor, rfl⟩⟩
  -- Compute the grounded premises and conclusion at `ν` (via `groundAfter ν μ = θ0`):
  let Dg : Clause T := Lit.pos (Rn (Sc (Sp Tt)) Tt) (Rn (Sp Tt) (St Tt)) hruns_lt.le ::ₘ 0
  let Mg : Clause T := ne h0 (Rn (Sc (Sp Tt)) Tt) ::ₘ eqn (Sp Tt) Tt ::ₘ 0
  let Eg : Clause T := ne h0 (Rn (Sp Tt) (St Tt)) ::ₘ eqn (Sp Tt) Tt ::ₘ 0
  have hSideG : NClause.ground ν (sideC.subst μ) = Dg := by
    rw [NClause.ground_subst, hνμ]
    show (Lit.make false (θ0.groundTerm lSide) (θ0.groundTerm rSide) ::ₘ 0 : Clause T) = Dg
    rw [hgl, hgr]
    dsimp only [Dg]
    congr 1
    exact Lit.make_false_eq_pos hruns_lt.le
  have hMainG : NClause.ground ν (mainC.subst μ) = Mg := by
    rw [NClause.ground_subst, hνμ]
    show (Lit.make true (θ0.groundTerm mainL.lhs) (θ0.groundTerm mainL.rhs) ::ₘ
      Lit.make false (θ0.groundTerm (ntSp (.var 3))) (θ0.groundTerm ntTt) ::ₘ 0 : Clause T) = Mg
    rw [hgmL, hgmR, groundTerm_ntSp]
    show ne (Rn (Sc (Sp Tt)) Tt) h0 ::ₘ eqn (Sp Tt) Tt ::ₘ 0 = Mg
    rw [ne_comm']
  have hConclG : NClause.ground ν ((supConclusion .hole rSide [] mainL [mainR]).subst μ) = Eg := by
    rw [NClause.ground_subst, hνμ]
    show (Lit.make true (θ0.groundTerm rSide) (θ0.groundTerm mainL.rhs) ::ₘ
      Lit.make false (θ0.groundTerm (ntSp (.var 3))) (θ0.groundTerm ntTt) ::ₘ 0 : Clause T) = Eg
    rw [hgr, hgmR, groundTerm_ntSp]
    show ne (Rn (Sp Tt) (St Tt)) h0 ::ₘ eqn (Sp Tt) Tt ::ₘ 0 = Eg
    rw [ne_comm']
  -- Show `inducedSel` selects `none` on both `Dg` and `Mg`:
  let selInd := inducedSel clockedNSel {C | C ∈ outNClauses parity}
  have hSelDg : selInd.sel Dg = none := by
    cases hs : selInd.sel Dg with
    | none => rfl
    | some L =>
      have hmem := selInd.mem hs
      have hneg := selInd.negative hs
      have hEq : L = Lit.pos (Rn (Sc (Sp Tt)) Tt) (Rn (Sp Tt) (St Tt)) hruns_lt.le := Multiset.mem_singleton.mp hmem
      rw [hEq] at hneg
      simp [Lit.pos] at hneg
  have hSelMg : selInd.sel Mg = none := by
    have hMgIn : Mg ∈ groundInstances {C | C ∈ outNClauses parity} := by
      let θM : Grounding sig := fun | 0 => Sc (Sp Tt) | _ => Tt
      refine ⟨Csep, hCsep_mem, θM, ?_⟩
      show (Lit.make false (θM.groundTerm (ntSp nvC)) (θM.groundTerm ntTt) ::ₘ
        Lit.make true (θM.groundTerm ntH0) (θM.groundTerm (ntRn nvT nvC)) ::ₘ 0 : Clause T) = Mg
      rw [groundTerm_ntSp, groundTerm_ntRn]
      exact Multiset.cons_swap _ _ _
    obtain ⟨C, hC, θ, hCθ, hsel⟩ := inducedSel_spec clockedNSel hMgIn
    rw [hsel]
    have hlen : C.length = 2 := by
      have hc := congrArg Multiset.card hCθ
      simp only [NClause.ground, Multiset.coe_card, List.length_map, Mg, Multiset.card_cons, Multiset.card_zero] at hc
      exact hc
    have hpos : ∃ L ∈ C, L.negative = false := by
      have hmem : eqn (Sp Tt) Tt ∈ NClause.ground θ C := by
        rw [hCθ]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
      obtain ⟨L, hL, hLeq⟩ := NClause.exists_of_mem_ground hmem
      refine ⟨L, hL, ?_⟩
      have := congrArg Lit.negative hLeq
      simpa [NLit.ground_negative, eqn] using this
    simp only [outNClauses, parity, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hC
    rcases hC with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl) | ⟨r, hr, rfl⟩
    · cases hlen
    · cases hlen
    · cases hlen
    · cases hlen
    · cases hlen
    · cases hlen
    · cases hlen
    · cases hlen
    · rfl
    · cases hlen
    · cases hlen
    · obtain ⟨L, hL, hLf⟩ := hpos; simp [nNe] at hL; rcases hL with rfl | rfl <;> cases hLf
    · obtain ⟨L, hL, hLf⟩ := hpos; simp [nNe] at hL; rcases hL with rfl | rfl <;> cases hLf
    · obtain ⟨L, hL, hLf⟩ := hpos; simp [nNe] at hL; rcases hL with rfl | rfl <;> cases hLf
    · obtain ⟨L, hL, hLf⟩ := hpos; simp [nNe] at hL; rcases hL with rfl | rfl <;> cases hLf
    · cases hlen
    · obtain ⟨L, hL, hLf⟩ := hpos; simp [nNe] at hL; rcases hL with rfl | rfl <;> cases hLf
    · obtain ⟨L, hL, hLf⟩ := hpos; simp [nNe] at hL; rcases hL with rfl | rfl <;> cases hLf
    · obtain ⟨L, hL, hLf⟩ := hpos; simp [nNe] at hL; rcases hL with rfl | rfl <;> cases hLf
    · obtain ⟨L, hL, hLf⟩ := hpos; simp [nNe] at hL; rcases hL with rfl | rfl <;> cases hLf
    · cases hlen
  -- Build the ground `SelInference`:
  have hInfG : SelInference selInd (some Dg) Mg Eg := by
    have hMainNeg : (ne h0 (Rn (Sc (Sp Tt)) Tt)).negative = true := rfl
    have hMainLhs : (ne h0 (Rn (Sc (Sp Tt)) Tt)).lhs = Ctx.hole.fill (Rn (Sc (Sp Tt)) Tt) := by
      simp [ne, Lit.make_lhs, max_eq_right hh0_lt_Rn.le, Ctx.fill]
    have hMainRhs : (ne h0 (Rn (Sc (Sp Tt)) Tt)).rhs = h0 := by
      simp [ne, Lit.make, hh0_lt_Rn.le]
    have hMainStrict : (ne h0 (Rn (Sc (Sp Tt)) Tt)).rhs < (ne h0 (Rn (Sc (Sp Tt)) Tt)).lhs := by
      rw [hMainRhs, hMainLhs]; exact hh0_lt_Rn
    have hEgEq : Lit.make true (Ctx.hole.fill (Rn (Sp Tt) (St Tt))) (ne h0 (Rn (Sc (Sp Tt)) Tt)).rhs ::ₘ
        ((0 : Clause T) + (eqn (Sp Tt) Tt ::ₘ 0)) = Eg := by
      simp only [Ctx.fill, hMainRhs, zero_add, Eg]
      congr 1
      exact ne_comm' _ _
    rw [← hEgEq]
    exact SelInference.negSup (0 : Clause T) (eqn (Sp Tt) Tt ::ₘ 0) (ne h0 (Rn (Sc (Sp Tt)) Tt)) .hole
      hruns_lt hSelDg (fun M hM => absurd hM (Multiset.notMem_zero _)) hMainNeg hMainLhs hMainStrict
      (Or.inr ⟨hSelMg, fun M hM => by
        have hMeq : M = eqn (Sp Tt) Tt := Multiset.mem_singleton.mp hM
        rw [hMeq]; exact hMainLitLt.le⟩)
  -- Apply `hsat` at `ν`:
  have hRed : RedundantInference (groundInstances {C | C ∈ outNClauses parity}) Mg Eg := by
    have hr := hsat (some sideC) mainC μ _ false hinfN hcopies ν (by
      show SelInference selInd (some (NClause.ground ν (sideC.subst μ))) _ _
      rw [hSideG, hMainG, hConclG]
      exact hInfG)
    rwa [hMainG, hConclG] at hr
  -- Refute `hRed` using `unsortCongruence`:
  have hModE : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Models unsortCongruence.rel Eg := by
    apply hRed unsortCongruence
    intro G ⟨hGmem, hGlt⟩
    obtain ⟨C, hC, θ, rfl⟩ := hGmem
    have hEqHolds : ∀ a b : T, evalUnsort a = evalUnsort b → (eqn a b).Holds unsortCongruence.rel := fun a b h =>
      (Lit.holds_make (R := unsortCongruence.rel) (fun _ _ h => h.symm) false a b).mpr h
    have hNeHolds : ∀ a b : T, evalUnsort a ≠ evalUnsort b → (ne a b).Holds unsortCongruence.rel := fun a b h =>
      (Lit.holds_make (R := unsortCongruence.rel) (fun _ _ h => h.symm) true a b).mpr h
    have hH0v : evalUnsort (H parity.out0) = 2 := by
      simp only [H, parity, askEven, emb, evalUnsort, evalUnsort_St, evalUnsort_P, unsortP, unsortSt]
    have hH1v : evalUnsort (H parity.out1) = 3 := by
      simp only [H, parity, askEven, emb, evalUnsort, evalUnsort_St, evalUnsort_P, unsortP, unsortSt]
    -- Finite `Fin 8` checks for all 22 universally valid clauses + Clause 8 uniqueness:
    have hc1 : ∀ a b : Fin 8, unsortRn (unsortSc a) b = unsortRn a (unsortSt b) := by decide
    have hc6 : ∀ a : Fin 8, unsortRn a 2 = 2 := by decide
    have hc7 : ∀ a : Fin 8, unsortRn a 3 = 3 := by decide
    have hc8 : ∀ a b : Fin 8, unsortSp b = 4 ∨ 2 ≠ unsortRn a b ∨ (a = 7 ∧ b = 4) := by decide
    have hc11 : ∀ a b : Fin 8, 3 ≠ unsortRn a b ∨ unsortSp b ≠ 4 := by decide
    have hc12 : ∀ a b : Fin 8, unsortSp b ≠ 4 ∨ 3 ≠ unsortRn a b := by decide
    have hc13 : ∀ b : Fin 8, unsortSp b ≠ 4 ∨ 3 ≠ b := by decide
    have hc14 : ∀ a b : Fin 8, unsortSp b ≠ 4 ∨ 3 ≠ unsortRn a (unsortSt b) := by decide
    have hc16 : ∀ a b : Fin 8, 3 ≠ b ∨ 2 ≠ unsortRn a b := by decide
    have hc17 : ∀ a b c : Fin 8, 3 ≠ unsortRn a b ∨ 2 ≠ unsortRn c b := by decide
    have hc18 : ∀ a b c : Fin 8, 2 ≠ unsortRn c b ∨ 3 ≠ unsortRn a (unsortSt b) := by decide
    have hc19 : ∀ a b : Fin 8, 2 ≠ b ∨ 3 ≠ unsortRn a (unsortSt b) := by decide
    have hr2 : ∀ x : Fin 8, unsortSt (unsortP (unsortP 0 0) (unsortP 0 (unsortP 0 x))) = unsortP (unsortP 0 0) x := by decide
    have hG1 : ∀ (L : NLit sig), (L.ground θ).Holds unsortCongruence.rel →
        Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Models unsortCongruence.rel (NClause.ground θ [L]) :=
      fun L h => ⟨L.ground θ, NClause.mem_ground List.mem_cons_self, h⟩
    have hG2L : ∀ (L1 L2 : NLit sig), (L1.ground θ).Holds unsortCongruence.rel →
        Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Models unsortCongruence.rel (NClause.ground θ [L1, L2]) :=
      fun L1 _ h => ⟨L1.ground θ, NClause.mem_ground List.mem_cons_self, h⟩
    have hG2R : ∀ (L1 L2 : NLit sig), (L2.ground θ).Holds unsortCongruence.rel →
        Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Models unsortCongruence.rel (NClause.ground θ [L1, L2]) :=
      fun _ L2 h => ⟨L2.ground θ, NClause.mem_ground (List.mem_cons_of_mem _ List.mem_cons_self), h⟩
    simp only [outNClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hC
    rcases hC with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl) | ⟨r, hr, rfl⟩
    · -- Clause 0: `Rn Z x = x`
      refine hG1 _ (hEqHolds _ _ ?_)
      rw [groundTerm_ntRn]; simp [Grounding.groundTerm, evalUnsort_Rn, evalUnsort, unsortRn]
    · -- Clause 1: `Rn (Sc t) x = Rn t (St x)`
      refine hG1 _ (hEqHolds _ _ ?_)
      rw [groundTerm_ntRn, groundTerm_ntSc, groundTerm_ntRn, groundTerm_ntSt]
      simp only [Grounding.groundTerm, evalUnsort_Rn, evalUnsort_Sc, evalUnsort_St]
      exact hc1 _ _
    · -- Clause 2: `h0 = H out0`
      refine hG1 _ (hEqHolds _ _ ?_)
      rw [groundTerm_ntH]; simp [Grounding.groundTerm, evalUnsort, hH0v]
    · -- Clause 3: `h1 = H out1`
      refine hG1 _ (hEqHolds _ _ ?_)
      rw [groundTerm_ntH]; simp [Grounding.groundTerm, evalUnsort, hH1v]
    · -- Clause 4: `St (H out0) = H out0`
      refine hG1 _ (hEqHolds _ _ ?_)
      rw [groundTerm_ntSt, groundTerm_ntH]; simp [evalUnsort_St, hH0v, unsortSt]
    · -- Clause 5: `St (H out1) = H out1`
      refine hG1 _ (hEqHolds _ _ ?_)
      rw [groundTerm_ntSt, groundTerm_ntH]; simp [evalUnsort_St, hH1v, unsortSt]
    · -- Clause 6: `Rn t (H out0) = H out0`
      refine hG1 _ (hEqHolds _ _ ?_)
      rw [groundTerm_ntRn, groundTerm_ntH]
      simp only [Grounding.groundTerm, evalUnsort_Rn, hH0v]
      exact hc6 _
    · -- Clause 7: `Rn t (H out1) = H out1`
      refine hG1 _ (hEqHolds _ _ ?_)
      rw [groundTerm_ntRn, groundTerm_ntH]
      simp only [Grounding.groundTerm, evalUnsort_Rn, hH1v]
      exact hc7 _
    · -- Clause 8: `Sp x = Tt ∨ h0 ≠ Rn t x` — only falsified at `evalUnsort t = 7 ∧ evalUnsort x = 4`, which contradicts `hGlt`.
      rcases hc8 (evalUnsort (θ 0)) (evalUnsort (θ 1)) with hsp | hrn | ⟨ht7, hx4⟩
      · exact hG2L _ _ (hEqHolds _ _ (by rw [groundTerm_ntSp]; simp [Grounding.groundTerm, evalUnsort_Sp, evalUnsort, hsp]))
      · exact hG2R _ _ (hNeHolds _ _ (by rw [groundTerm_ntRn]; simp [Grounding.groundTerm, evalUnsort, evalUnsort_Rn, hrn]))
      · exfalso
        have hGeq : NClause.ground θ [nEq (ntSp nvC) ntTt, nNe ntH0 (ntRn nvT nvC)] =
            ne h0 (Rn (θ 0) (θ 1)) ::ₘ eqn (Sp (θ 1)) Tt ::ₘ 0 := by
          show (Lit.make false (θ.groundTerm (ntSp nvC)) (θ.groundTerm ntTt) ::ₘ
            Lit.make true (θ.groundTerm ntH0) (θ.groundTerm (ntRn nvT nvC)) ::ₘ 0 : Clause T) = _
          rw [groundTerm_ntSp, groundTerm_ntRn]
          exact Multiset.cons_swap _ _ _
        rw [hGeq] at hGlt
        have ht_ge : Sc (Sp Tt) ≤ θ 0 := (unsort_lower_bounds (θ 0)).2 ht7
        have hx_ge : Tt ≤ θ 1 := Tt_le_all (θ 1)
        have hK1 : ne h0 (Rn (Sc (Sp Tt)) Tt) ≤ ne h0 (Rn (θ 0) (θ 1)) := by
          rw [ne_comm' h0 (Rn (Sc (Sp Tt)) Tt), ne_comm' h0 (Rn (θ 0) (θ 1))]
          exact Lit.make_le_make true (Rn_le_of_le ht_ge hx_ge) le_rfl
        have hK2 : eqn (Sp Tt) Tt ≤ eqn (Sp (θ 1)) Tt :=
          Lit.make_le_make false (Sp_le_of_le hx_ge) le_rfl
        exact not_clauseLT_pair_of_le hMainLitLt hK1 hK2 hGlt
    · -- Clause 9: `h0 ≠ h1`
      exact hG1 _ (hNeHolds _ _ (by simp [Grounding.groundTerm, evalUnsort]))
    · -- Clause 10: `H out0 ≠ H out1`
      exact hG1 _ (hNeHolds _ _ (by rw [groundTerm_ntH, groundTerm_ntH]; simp [hH0v, hH1v]))
    · -- Clause 11: `h1 ≠ Rn t x ∨ Sp x ≠ Tt`
      rcases hc11 (evalUnsort (θ 0)) (evalUnsort (θ 1)) with h1 | h2
      · exact hG2L _ _ (hNeHolds _ _ (by rw [groundTerm_ntRn]; simp [Grounding.groundTerm, evalUnsort, evalUnsort_Rn, h1]))
      · exact hG2R _ _ (hNeHolds _ _ (by rw [groundTerm_ntSp]; simp [Grounding.groundTerm, evalUnsort, evalUnsort_Sp, h2]))
    · -- Clause 12: `Sp x ≠ Tt ∨ H out1 ≠ Rn t x`
      rcases hc12 (evalUnsort (θ 0)) (evalUnsort (θ 1)) with h1 | h2
      · exact hG2L _ _ (hNeHolds _ _ (by rw [groundTerm_ntSp]; simp [Grounding.groundTerm, evalUnsort, evalUnsort_Sp, h1]))
      · exact hG2R _ _ (hNeHolds _ _ (by rw [groundTerm_ntH, groundTerm_ntRn]; simp [Grounding.groundTerm, evalUnsort_Rn, hH1v, h2]))
    · -- Clause 13: `Sp x ≠ Tt ∨ H out1 ≠ x`
      rcases hc13 (evalUnsort (θ 1)) with h1 | h2
      · exact hG2L _ _ (hNeHolds _ _ (by rw [groundTerm_ntSp]; simp [Grounding.groundTerm, evalUnsort, evalUnsort_Sp, h1]))
      · exact hG2R _ _ (hNeHolds _ _ (by rw [groundTerm_ntH]; simp [Grounding.groundTerm, hH1v, h2]))
    · -- Clause 14: `Sp x ≠ Tt ∨ H out1 ≠ Rn t (St x)`
      rcases hc14 (evalUnsort (θ 0)) (evalUnsort (θ 1)) with h1 | h2
      · exact hG2L _ _ (hNeHolds _ _ (by rw [groundTerm_ntSp]; simp [Grounding.groundTerm, evalUnsort, evalUnsort_Sp, h1]))
      · exact hG2R _ _ (hNeHolds _ _ (by rw [groundTerm_ntH, groundTerm_ntRn, groundTerm_ntSt]; simp [Grounding.groundTerm, evalUnsort_Rn, evalUnsort_St, hH1v, h2]))
    · -- Clause 15: `Sp (H out1) ≠ Tt`
      exact hG1 _ (hNeHolds _ _ (by rw [groundTerm_ntSp, groundTerm_ntH]; simp [Grounding.groundTerm, evalUnsort, evalUnsort_Sp, hH1v, unsortSp]))
    · -- Clause 16: `H out1 ≠ x ∨ H out0 ≠ Rn t x`
      rcases hc16 (evalUnsort (θ 0)) (evalUnsort (θ 1)) with h1 | h2
      · exact hG2L _ _ (hNeHolds _ _ (by rw [groundTerm_ntH]; simp [Grounding.groundTerm, hH1v, h1]))
      · exact hG2R _ _ (hNeHolds _ _ (by rw [groundTerm_ntH, groundTerm_ntRn]; simp [Grounding.groundTerm, evalUnsort_Rn, hH0v, h2]))
    · -- Clause 17: `H out1 ≠ Rn t x ∨ H out0 ≠ Rn u x`
      rcases hc17 (evalUnsort (θ 0)) (evalUnsort (θ 1)) (evalUnsort (θ 2)) with h1 | h2
      · exact hG2L _ _ (hNeHolds _ _ (by rw [groundTerm_ntH, groundTerm_ntRn]; simp [Grounding.groundTerm, evalUnsort_Rn, hH1v, h1]))
      · exact hG2R _ _ (hNeHolds _ _ (by rw [groundTerm_ntH, groundTerm_ntRn]; simp [Grounding.groundTerm, evalUnsort_Rn, hH0v, h2]))
    · -- Clause 18: `H out0 ≠ Rn u x ∨ H out1 ≠ Rn t (St x)`
      rcases hc18 (evalUnsort (θ 0)) (evalUnsort (θ 1)) (evalUnsort (θ 2)) with h1 | h2
      · exact hG2L _ _ (hNeHolds _ _ (by rw [groundTerm_ntH, groundTerm_ntRn]; simp [Grounding.groundTerm, evalUnsort_Rn, hH0v, h1]))
      · exact hG2R _ _ (hNeHolds _ _ (by rw [groundTerm_ntH, groundTerm_ntRn, groundTerm_ntSt]; simp [Grounding.groundTerm, evalUnsort_Rn, evalUnsort_St, hH1v, h2]))
    · -- Clause 19: `H out0 ≠ x ∨ H out1 ≠ Rn t (St x)`
      rcases hc19 (evalUnsort (θ 0)) (evalUnsort (θ 1)) with h1 | h2
      · exact hG2L _ _ (hNeHolds _ _ (by rw [groundTerm_ntH]; simp [Grounding.groundTerm, hH0v, h1]))
      · exact hG2R _ _ (hNeHolds _ _ (by rw [groundTerm_ntH, groundTerm_ntRn, groundTerm_ntSt]; simp [Grounding.groundTerm, evalUnsort_Rn, evalUnsort_St, hH1v, h2]))
    · -- Rules of `parity` (3 rules):
      simp only [parity, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · refine hG1 _ (hEqHolds _ _ ?_)
        rw [groundTerm_ntSt, groundTerm_ntPat, groundTerm_ntPat]
        simp [pat, evalUnsort, evalUnsort_St, evalUnsort_P, unsortP, unsortSt]
      · refine hG1 _ (hEqHolds _ _ ?_)
        rw [groundTerm_ntSt, groundTerm_ntPat, groundTerm_ntPat]
        simp [pat, evalUnsort, evalUnsort_St, evalUnsort_P, unsortP, unsortSt]
      · refine hG1 _ (hEqHolds _ _ ?_)
        rw [groundTerm_ntSt, groundTerm_ntPat, groundTerm_ntPat]
        simp only [pat, evalUnsort, evalUnsort_St, evalUnsort_P]
        exact hr2 _
  -- Yet `Eg` is false in `unsortCongruence`.
  rcases models_cons.mp hModE with hE1 | hE2
  · have hne : evalUnsort h0 ≠ evalUnsort (Rn (Sp Tt) (St Tt)) :=
      (Lit.holds_make (R := unsortCongruence.rel) (fun _ _ h => h.symm) true h0 (Rn (Sp Tt) (St Tt))).mp hE1
    exact hne (by simp [evalUnsort, evalUnsort_Rn, evalUnsort_Sp, evalUnsort_St, unsortSp, unsortSt, unsortRn])
  · rcases models_cons.mp hE2 with hE2a | hE2b
    · have heq : evalUnsort (Sp Tt) = evalUnsort Tt :=
        (Lit.holds_make (R := unsortCongruence.rel) (fun _ _ h => h.symm) false (Sp Tt) Tt).mp hE2a
      simp [evalUnsort, evalUnsort_Sp, unsortSp] at heq
    · obtain ⟨_, hmem, _⟩ := hE2b
      exact Multiset.notMem_zero _ hmem

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.groundDataInstances_outNClauses
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.effectiveSel_agrees_clockedNSel
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.outNClauses_dataPosClosed
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.outNClauses_dataNSelSaturated
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.DataNSelSaturated.selSaturated
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.outNClauses_not_unsorted_NSelSaturated
