module

public import Mettapedia.Languages.Lean.Spec.InertShapeInversion
import all Lean.Level

/-!
# Structural transfer of conversion inversion and non-conservative negative control

This module establishes the abstract transfer behavior of conversion inversion:

1. `SortMorphism`: any syntax-directed translation preserving `Sort`, `forallE`,
   and `Revision.Derives` unconditionally transfers **sort inversion** and
   **`Sort ≠ forallE` disjointness** from target to source, and transfers
   **product inversion** whenever it reflects domain/codomain paths.
2. `ConservativeRetraction`: when a `SortMorphism` `ρ : t → u` has a backward
   transport on `Derives` and retracts every formed type (`A ≡ ρ A`), both sort
   and product inversion transfer unconditionally from `u` to `t`.
3. `smallToLarge`: concrete `SortMorphism` from `admitted natSmall` into
   `natTheory` (`Nat.rec [] ↦ Nat.rec [.zero]`), demonstrating forward sort
   transfer without needing conservativity.
4. Machine-checked negative control (`piEqTheory ↪ cdEqTheory ⇄ oneConstTheory`):
   `Revision.Grows piEqTheory cdEqTheory` holds and `cdEqTheory` satisfies full
   sort and product inversion (by `ConservativeRetraction` onto the inert theory
   `oneConstTheory`). Consequently `piEqTheory` satisfies sort inversion by
   forward transfer, yet `piEqTheory` **fails product inversion**, witnessed by
   a finite-shape model `PiEqLE` (interpreting `c ↦ S0 := ∀ ⊥, ⊥` and `d ↦ ⊥`
   and erasing `≤ S0` inside `forallE` codomains) that equates `∀ _ : Prop, c`
   with `∀ _ : Prop, d` while separating `c` from `d` at top level.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.InversionTransfer

open Mettapedia.Languages.Lean.Spec.NatWeakHead
open Mettapedia.Languages.Lean.Spec.NatShapeLattice
open Mettapedia.Languages.Lean.Spec.NatShapeLogRel
open Mettapedia.Languages.Lean.Spec.InertShapeInversion
open Revision (Theory Derives Grows)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)

/-! ## 1. `SortMorphism` and `ConservativeRetraction` -/

/-- Map an expression translation over a local declaration. -/
def mapLocalDecl (τ : Expr → Expr) : LocalDecl → LocalDecl
  | .cdecl A => .cdecl (τ A)
  | .ldecl A v => .ldecl (τ A) (τ v)

/-- Map an expression translation over a local context. -/
def mapCtx (τ : Expr → Expr) (Γ : List LocalDecl) : List LocalDecl :=
  Γ.map (mapLocalDecl τ)

@[simp] theorem mapCtx_nil (τ : Expr → Expr) : mapCtx τ [] = [] := rfl
@[simp] theorem mapCtx_cdecl (τ : Expr → Expr) (A : Expr) (Γ : List LocalDecl) :
    mapCtx τ (.cdecl A :: Γ) = .cdecl (τ A) :: mapCtx τ Γ := rfl
@[simp] theorem mapCtx_ldecl (τ : Expr → Expr) (A v : Expr) (Γ : List LocalDecl) :
    mapCtx τ (.ldecl A v :: Γ) = .ldecl (τ A) (τ v) :: mapCtx τ Γ := rfl

theorem mapCtx_id (Γ : List LocalDecl) : mapCtx id Γ = Γ := by
  induction Γ with
  | nil => rfl
  | cons d tl ih => cases d <;> exact congrArg (List.cons _) ih

/-- A sound forward translation from theory `t` to theory `u` preserving sorts,
dependent products, and `Revision.Derives`. -/
structure SortMorphism (t u : Theory) (U : Nat) (τ : Expr → Expr) : Prop where
  map_sort : ∀ l, τ (.sort l) = .sort l
  map_forallE : ∀ A B, τ (.forallE A B) = .forallE (τ A) (τ B)
  map_derives : ∀ {Γ x y T}, Derives t U .safe Γ x y T →
    Derives u U .safe (mapCtx τ Γ) (τ x) (τ y) (τ T)

namespace SortMorphism

theorem ofGrows {t u : Theory} (U : Nat) (h : Grows t u) : SortMorphism t u U id where
  map_sort _ := rfl
  map_forallE _ _ := rfl
  map_derives d := by rw [mapCtx_id]; exact d.weakenTheory h

theorem map_ctx {t u : Theory} {U : Nat} {τ : Expr → Expr} (M : SortMorphism t u U τ)
    {Γ : List LocalDecl} (hctx : InertCtx t U Γ) : InertCtx u U (mapCtx τ Γ) := by
  induction hctx with
  | nil => exact .nil
  | cdecl _ hA ih =>
    have hA' := M.map_derives hA
    rw [M.map_sort] at hA'
    exact .cdecl ih hA'
  | ldecl _ hA hv ih =>
    have hA' := M.map_derives hA
    rw [M.map_sort] at hA'
    exact .ldecl ih hA' (M.map_derives hv)

theorem map_path {t u : Theory} {U : Nat} {τ : Expr → Expr} (M : SortMorphism t u U τ)
    {Γ : List LocalDecl} {A B : Expr} (p : TypePath t U .safe Γ A B) :
    TypePath u U .safe (mapCtx τ Γ) (τ A) (τ B) := by
  induction p with
  | same => exact .same
  | next _ h ih =>
    have h' := M.map_derives h
    rw [M.map_sort] at h'
    exact .next ih h'

/-- Any `SortMorphism t u U τ` transfers sort inversion from `u` to `t`. -/
public theorem transfer_sorts {t u : Theory} {U : Nat} {τ : Expr → Expr}
    (M : SortMorphism t u U τ)
    (hu : ∀ {Γ l m}, InertCtx u U Γ → TypePath u U .safe Γ (.sort l) (.sort m) → l ≈ m)
    {Γ : List LocalDecl} {l m : VLevel}
    (hctx : InertCtx t U Γ) (p : TypePath t U .safe Γ (.sort l) (.sort m)) : l ≈ m := by
  have p' := M.map_path p
  rw [M.map_sort, M.map_sort] at p'
  exact hu (M.map_ctx hctx) p'

/-- Any `SortMorphism t u U τ` transfers `Sort ≠ forallE` disjointness from `u` to `t`. -/
public theorem transfer_sort_forallE_false {t u : Theory} {U : Nat} {τ : Expr → Expr}
    (M : SortMorphism t u U τ)
    (hu : ∀ {Γ l A B}, InertCtx u U Γ → ¬ TypePath u U .safe Γ (.sort l) (.forallE A B))
    {Γ : List LocalDecl} {l : VLevel} {A B : Expr}
    (hctx : InertCtx t U Γ) : ¬ TypePath t U .safe Γ (.sort l) (.forallE A B) := by
  intro p
  have p' := M.map_path p
  rw [M.map_sort, M.map_forallE] at p'
  exact hu (M.map_ctx hctx) p'

/-- A `SortMorphism` transfers product inversion whenever it reflects domain and
codomain paths. -/
public theorem transfer_forallE_of_reflect {t u : Theory} {U : Nat} {τ : Expr → Expr}
    (M : SortMorphism t u U τ)
    (hu : ∀ {Γ A B C D}, InertCtx u U Γ →
      TypePath u U .safe Γ (.forallE A B) (.forallE C D) →
      TypePath u U .safe Γ A C ∧ TypePath u U .safe (.cdecl A :: Γ) B D)
    {Γ : List LocalDecl} {A B C D : Expr}
    (hctx : InertCtx t U Γ) (p : TypePath t U .safe Γ (.forallE A B) (.forallE C D))
    (hreflDom : TypePath u U .safe (mapCtx τ Γ) (τ A) (τ C) → TypePath t U .safe Γ A C)
    (hreflCod : TypePath u U .safe (.cdecl (τ A) :: mapCtx τ Γ) (τ B) (τ D) →
      TypePath t U .safe (.cdecl A :: Γ) B D) :
    TypePath t U .safe Γ A C ∧ TypePath t U .safe (.cdecl A :: Γ) B D := by
  have p' := M.map_path p
  rw [M.map_forallE, M.map_forallE] at p'
  obtain ⟨pDom, pCod⟩ := hu (M.map_ctx hctx) p'
  exact ⟨hreflDom pDom, hreflCod pCod⟩

end SortMorphism

/-- A conservative retraction from `t` onto `u` via `ρ`: every derivation in `u`
over `mapCtx ρ Γ` transports back to `t` over `Γ`, and every formed type `A` in `t`
is convertible to `ρ A`. -/
structure ConservativeRetraction (t u : Theory) (U : Nat) (ρ : Expr → Expr) : Prop where
  closed : EnvClosed t.visible t.equations
  products : RevisionProducts.Signature t .safe
  forward : SortMorphism t u U ρ
  backward : ∀ {Γ x y T}, InertCtx t U Γ →
    Derives u U .safe (mapCtx ρ Γ) x y T → Derives t U .safe Γ x y T
  retract_formed : ∀ {Γ A w}, InertCtx t U Γ → Derives t U .safe Γ A A (.sort w) →
    TypePath t U .safe Γ A (ρ A)

namespace ConservativeRetraction

private theorem ctx_values {t u : Theory} {U : Nat} {ρ : Expr → Expr}
    (R : ConservativeRetraction t u U ρ) {Γ : List LocalDecl} (hctx : InertCtx t U Γ) :
    RevisionProducts.Values t .safe U Γ := by
  induction hctx with
  | nil => intro _ _ _ h; cases h
  | cdecl _ _ ih => exact ih.extend R.closed _ (by nofun)
  | ldecl _ _ hv ih =>
    exact ih.extend R.closed _ (by
      intro _ _ eq; cases eq
      exact (RevisionProducts.endpoints R.closed R.products hv ih).1)

theorem backward_path {t u : Theory} {U : Nat} {ρ : Expr → Expr}
    (R : ConservativeRetraction t u U ρ) {Γ : List LocalDecl} {A B : Expr}
    (hctx : InertCtx t U Γ) (p : TypePath u U .safe (mapCtx ρ Γ) A B) :
    TypePath t U .safe Γ A B := by
  induction p with
  | same => exact .same
  | next _ h ih => exact .next ih (R.backward hctx h)

private theorem pathNE_endpoints {t : Theory} {U : Nat} {Γ : List LocalDecl} {A B : Expr}
    (p : InertPathNE t U Γ A B) :
    (∃ w, Derives t U .safe Γ A A (.sort w)) ∧ (∃ w, Derives t U .safe Γ B B (.sort w)) := by
  induction p with
  | one h => exact ⟨⟨_, h.trans h.symm⟩, ⟨_, h.symm.trans h⟩⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩

/-- A `ConservativeRetraction` unconditionally transfers sort inversion from `u` to `t`. -/
public theorem transfer_sorts {t u : Theory} {U : Nat} {ρ : Expr → Expr}
    (R : ConservativeRetraction t u U ρ)
    (hu : ∀ {Γ l m}, InertCtx u U Γ → TypePath u U .safe Γ (.sort l) (.sort m) → l ≈ m)
    {Γ : List LocalDecl} {l m : VLevel}
    (hctx : InertCtx t U Γ) (p : TypePath t U .safe Γ (.sort l) (.sort m)) : l ≈ m :=
  R.forward.transfer_sorts hu hctx p

/-- A `ConservativeRetraction` unconditionally transfers `Sort ≠ forallE` disjointness. -/
public theorem transfer_sort_forallE_false {t u : Theory} {U : Nat} {ρ : Expr → Expr}
    (R : ConservativeRetraction t u U ρ)
    (hu : ∀ {Γ l A B}, InertCtx u U Γ → ¬ TypePath u U .safe Γ (.sort l) (.forallE A B))
    {Γ : List LocalDecl} {l : VLevel} {A B : Expr}
    (hctx : InertCtx t U Γ) : ¬ TypePath t U .safe Γ (.sort l) (.forallE A B) :=
  R.forward.transfer_sort_forallE_false hu hctx

/-- A `ConservativeRetraction` unconditionally transfers product inversion from `u` to `t`. -/
public theorem transfer_forallE {t u : Theory} {U : Nat} {ρ : Expr → Expr}
    (R : ConservativeRetraction t u U ρ)
    (hu : ∀ {Γ A B C D}, InertCtx u U Γ →
      TypePath u U .safe Γ (.forallE A B) (.forallE C D) →
      TypePath u U .safe Γ A C ∧ TypePath u U .safe (.cdecl A :: Γ) B D)
    {Γ : List LocalDecl} {A B C D : Expr}
    (hctx : InertCtx t U Γ) (p : TypePath t U .safe Γ (.forallE A B) (.forallE C D)) :
    TypePath t U .safe Γ A C ∧ TypePath t U .safe (.cdecl A :: Γ) B D := by
  rcases InertPath.cases_eq_or_ne p with h | hne
  · injection h with h1 h2; subst h1; subst h2; exact ⟨.same, .same⟩
  · obtain ⟨⟨_, hAB⟩, ⟨_, hCD⟩⟩ := pathNE_endpoints hne
    obtain ⟨⟨_, hA⟩, ⟨_, hB⟩⟩ :=
      (RevisionProducts.endpoints R.closed R.products hAB (R.ctx_values hctx)).1 A B rfl
    obtain ⟨⟨_, hC⟩, ⟨_, hD⟩⟩ :=
      (RevisionProducts.endpoints R.closed R.products hCD (R.ctx_values hctx)).1 C D rfl
    have p' := R.forward.map_path p
    rw [R.forward.map_forallE, R.forward.map_forallE] at p'
    obtain ⟨pDom_u, pCod_u⟩ := hu (R.forward.map_ctx hctx) p'
    have pDom_ρ : TypePath t U .safe Γ (ρ A) (ρ C) := R.backward_path hctx pDom_u
    have pAC : TypePath t U .safe Γ A C :=
      (R.retract_formed hctx hA).trans (pDom_ρ.trans (R.retract_formed hctx hC).symm)
    have hctxA : InertCtx t U (.cdecl A :: Γ) := .cdecl hctx hA
    have hctxC : InertCtx t U (.cdecl C :: Γ) := .cdecl hctx hC
    have pCod_ρ : TypePath t U .safe (.cdecl A :: Γ) (ρ B) (ρ D) :=
      R.backward_path hctxA (by simpa [mapCtx_cdecl] using pCod_u)
    have pD_in_A : TypePath t U .safe (.cdecl A :: Γ) D (ρ D) :=
      pAC.symm.change_cdecl_path R.closed (R.retract_formed hctxC hD)
    have pBD : TypePath t U .safe (.cdecl A :: Γ) B D :=
      (R.retract_formed hctxA hB).trans (pCod_ρ.trans pD_in_A.symm)
    exact ⟨pAC, pBD⟩

end ConservativeRetraction

/-! ## 2. Concrete forward `SortMorphism`: `admitted natSmall → natTheory` -/

abbrev natSmallTheory : Theory := Revision.HistoryControls.admitted Revision.Controls.natSmall

abbrev natSmallRecInfo : ConstInfo :=
  (Recursors.declared ⟨false, false, false, false, false⟩).record natDecl false 0

theorem natSmallRecInfo_type_eq : natSmallRecInfo.type = natRecType.instL [.zero] := rfl
theorem natSmallRecInfo_uvars_eq : natSmallRecInfo.uvars = 0 := rfl

theorem natSmallTheory_records_eq :
    Revision.Controls.natSmall.records =
      [natInductInfo, natZeroInfo, natSuccInfo, natSmallRecInfo] := rfl

theorem natSmallTheory_visible_lookup {c : Name} {ci : ConstInfo}
    (h : natSmallTheory.visible.lookup c = some ci) :
    (c = natName ∧ ci = natInductInfo) ∨
    (c = natZeroName ∧ ci = natZeroInfo) ∨
    (c = natSuccName ∧ ci = natSuccInfo) ∨
    (c = natRecName ∧ ci = natSmallRecInfo) := by
  change (natSmallTheory.env.lookup c).map ConstInfo.hideProof = some ci at h
  obtain ⟨raw, hit, rfl⟩ := Option.map_eq_some_iff.mp h
  change (Revision.Controls.natSmall.records.foldl Env.extend Env.empty).lookup c = some raw at hit
  rcases Env.lookup_foldl_extend hit with ⟨hmem, rfl⟩ | hempty
  · rw [natSmallTheory_records_eq] at hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact Or.inl ⟨rfl, rfl⟩
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · rcases List.mem_singleton.mp hmem with rfl
          exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · cases hempty

theorem natSmallTheory_no_delta {c : Name} {ci : ConstInfo}
    (h : natSmallTheory.visible.lookup c = some ci) : ci.deltaValue? = none := by
  rcases natSmallTheory_visible_lookup h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem natSmallTheory_index_eq (n : Name) :
    natSmallTheory.index n =
      if nameEqB natName n then some ⟨false, false, false, false, false⟩ else none := by
  change (Option.map Prod.snd
    (List.find? (fun p : InductiveType × Features => nameEqB p.1.name n)
      [(natDecl.types[0], ⟨false, false, false, false, false⟩)])).orElse (fun _ => none) = _
  simp only [List.find?]
  change (Option.map Prod.snd
    (match nameEqB natName n with
     | true => some (natDecl.types[0], (⟨false, false, false, false, false⟩ : Features))
     | false => none)).orElse (fun _ => none) = _
  cases nameEqB natName n <;> rfl

theorem natSmallTheory_no_proj {n : Name} : ¬ natSmallTheory.allow Features.projections n = true := by
  intro h
  rw [Theory.revised_allow rfl] at h
  obtain ⟨a, ha, hp⟩ := h
  rw [natSmallTheory_index_eq] at ha
  cases hcmp : nameEqB natName n
  · simp [hcmp] at ha
  · simp [hcmp] at ha; subst ha; cases hp

theorem natSmallTheory_no_eta {n : Name} : ¬ natSmallTheory.allow Features.eta n = true := by
  intro h
  rw [Theory.revised_allow rfl] at h
  obtain ⟨a, ha, hp⟩ := h
  rw [natSmallTheory_index_eq] at ha
  cases hcmp : nameEqB natName n
  · simp [hcmp] at ha
  · simp [hcmp] at ha; subst ha; cases hp

theorem natSmallTheory_no_equations (df : Equation) : ¬ natSmallTheory.equations df := fun h =>
  Revision.HistoryControls.small_stuck.2 ⟨df, h⟩

/-- Syntactic translation embedding `admitted natSmall` (`Nat.rec` with 0 universe params)
into `natTheory` (`Nat.rec` instantiated at `VLevel.zero`). -/
def natSmallTranslate : Expr → Expr
  | .bvar i => .bvar i
  | .sort l => .sort l
  | .const c ls => if c = natRecName ∧ ls = [] then .const natRecName [.zero] else .const c ls
  | .app f a => .app (natSmallTranslate f) (natSmallTranslate a)
  | .lam A b => .lam (natSmallTranslate A) (natSmallTranslate b)
  | .forallE A B => .forallE (natSmallTranslate A) (natSmallTranslate B)
  | .letE A v b => .letE (natSmallTranslate A) (natSmallTranslate v) (natSmallTranslate b)
  | .lit l => .lit l
  | .proj n i e => .proj n i (natSmallTranslate e)

theorem natSmallTranslate_liftN (e : Expr) (n k : Nat) :
    natSmallTranslate (e.liftN n k) = (natSmallTranslate e).liftN n k := by
  induction e generalizing k with
  | bvar | sort | lit => rfl
  | const c ls =>
    simp only [Expr.liftN, natSmallTranslate]
    split <;> rfl
  | app _ _ ihf iha => simp [Expr.liftN, natSmallTranslate, ihf, iha]
  | lam _ _ ihA ihb => simp [Expr.liftN, natSmallTranslate, ihA, ihb]
  | forallE _ _ ihA ihB => simp [Expr.liftN, natSmallTranslate, ihA, ihB]
  | letE _ _ _ ihA ihv ihb => simp [Expr.liftN, natSmallTranslate, ihA, ihv, ihb]
  | proj _ _ _ ihe => simp [Expr.liftN, natSmallTranslate, ihe]

theorem natSmallTranslate_lift (e : Expr) :
    natSmallTranslate e.lift = (natSmallTranslate e).lift :=
  natSmallTranslate_liftN e 1 0

theorem natSmallTranslate_inst (e a : Expr) (k : Nat) :
    natSmallTranslate (e.inst a k) = (natSmallTranslate e).inst (natSmallTranslate a) k := by
  induction e generalizing k with
  | bvar i =>
    simp only [Expr.inst, Expr.instVar, natSmallTranslate]
    split
    · rfl
    · split
      · exact natSmallTranslate_liftN a k 0
      · rfl
  | sort | lit => rfl
  | const c ls =>
    simp only [Expr.inst, natSmallTranslate]
    split <;> rfl
  | app _ _ ihf iha => simp [Expr.inst, natSmallTranslate, ihf, iha]
  | lam _ _ ihA ihb => simp [Expr.inst, natSmallTranslate, ihA, ihb]
  | forallE _ _ ihA ihB => simp [Expr.inst, natSmallTranslate, ihA, ihB]
  | letE _ _ _ ihA ihv ihb => simp [Expr.inst, natSmallTranslate, ihA, ihv, ihb]
  | proj _ _ _ ihe => simp [Expr.inst, natSmallTranslate, ihe]

theorem natSmallTranslate_natLitToConstructor (n : Nat) :
    natSmallTranslate (natLitToConstructor n) = natLitToConstructor n := by
  cases n with
  | zero => simp [natLitToConstructor, natSmallTranslate, natZeroName, natRecName, Lean4Lean.recName, natName]
  | succ k => simp [natLitToConstructor, natSmallTranslate, natSuccName, natRecName, Lean4Lean.recName, natName]

private theorem localTyLookup_mapCtx {τ : Expr → Expr}
    (hlift : ∀ e, τ e.lift = (τ e).lift) {Γ : List LocalDecl} {i : Nat} {A : Expr}
    (h : LocalTyLookup Γ i A) : LocalTyLookup (mapCtx τ Γ) i (τ A) := by
  induction h with
  | zeroC => rw [hlift]; exact .zeroC
  | zeroL => rw [hlift]; exact .zeroL
  | succ _ ih => rw [hlift]; exact .succ ih

private theorem localValLookup_mapCtx {τ : Expr → Expr}
    (hlift : ∀ e, τ e.lift = (τ e).lift) {Γ : List LocalDecl} {i : Nat} {v A : Expr}
    (h : LocalValLookup Γ i v A) : LocalValLookup (mapCtx τ Γ) i (τ v) (τ A) := by
  induction h with
  | zero => rw [hlift, hlift]; exact .zero
  | succ _ ih => rw [hlift, hlift]; exact .succ ih

/-- Concrete `SortMorphism` embedding `admitted natSmall` into `natTheory`. -/
public theorem smallToLarge (U : Nat) :
    SortMorphism natSmallTheory natTheory U natSmallTranslate where
  map_sort _ := rfl
  map_forallE _ _ := rfl
  map_derives {Γ x y T} h := by
    induction h with
    | bvar hv => exact .bvar (localTyLookup_mapCtx natSmallTranslate_lift hv)
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | sortDF wf₁ wf₂ eq => exact .sortDF wf₁ wf₂ eq
    | @constDF Γ c ci ls₁ ls₂ hit _ _ _ _ len heq =>
      rcases natSmallTheory_visible_lookup hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases ls₁ with
        | cons _ _ => cases len
        | nil =>
          cases heq
          have h1 : natSmallTranslate (.const natName []) = .const natName [] := by
            simp [natSmallTranslate, natName, natRecName, Lean4Lean.recName]
          have h2 : natSmallTranslate (natInductInfo.type.instL []) = .sort (.succ .zero) := rfl
          rw [h1, h2]; exact nat_const_typed
      · cases ls₁ with
        | cons _ _ => cases len
        | nil =>
          cases heq
          have h1 : natSmallTranslate (.const natZeroName []) = .const natZeroName [] := by
            simp [natSmallTranslate, natZeroName, natRecName, Lean4Lean.recName, natName]
          have h2 : natSmallTranslate (natZeroInfo.type.instL []) = .const natName [] := by
            simp [natZeroInfo, ConstInfo.type, Expr.instL, natSmallTranslate, natName, natRecName, Lean4Lean.recName]
          rw [h1, h2]; exact natZero_typed
      · cases ls₁ with
        | cons _ _ => cases len
        | nil =>
          cases heq
          have h1 : natSmallTranslate (.const natSuccName []) = .const natSuccName [] := by
            simp [natSmallTranslate, natSuccName, natRecName, Lean4Lean.recName, natName]
          have h2 : natSmallTranslate (natSuccInfo.type.instL []) =
              .forallE (.const natName []) (.const natName []) := by
            simp [natSuccInfo, ConstInfo.type, Expr.instL, natSmallTranslate, natName, natRecName, Lean4Lean.recName]
          rw [h1, h2]; exact natSucc_typed
      · cases ls₁ with
        | cons _ _ => cases len
        | nil =>
          cases heq
          have h1 : natSmallTranslate (.const natRecName []) = .const natRecName [.zero] := by
            simp [natSmallTranslate]
          have h2 : natSmallTranslate (natSmallRecInfo.type.instL []) = natRecType.instL [.zero] := by
            rw [natSmallRecInfo_type_eq]
            simp [natRecType, Expr.instL, VLevel.inst, natSmallTranslate,
              natName, natZeroName, natSuccName, natRecName, Lean4Lean.recName]
          rw [h1, h2]
          exact natRec_typed (U := U) trivial
    | appDF _ _ ihf iha =>
      rw [natSmallTranslate_inst]; exact .appDF ihf iha
    | lamDF _ _ ihA ihb => exact .lamDF ihA ihb
    | forallEDF _ _ ihA ihB => exact .forallEDF ihA ihB
    | defeqDF _ _ ihAB ihe => exact .defeqDF ihAB ihe
    | beta _ _ ihb iha =>
      rw [natSmallTranslate_inst, natSmallTranslate_inst]; exact .beta ihb iha
    | eta _ ih =>
      simp only [natSmallTranslate, natSmallTranslate_lift]; exact .eta ih
    | proofIrrel _ _ _ ihp ih₁ ih₂ => exact .proofIrrel ihp ih₁ ih₂
    | delta hit _ hval =>
      have hnone := natSmallTheory_no_delta hit; rw [hval] at hnone; cases hnone
    | extra law => exact (natSmallTheory_no_equations _ law).elim
    | bvarZeta hv => exact .bvarZeta (localValLookup_mapCtx natSmallTranslate_lift hv)
    | letDF _ _ _ ihA ihv ihb =>
      rw [natSmallTranslate_inst]; exact .letDF ihA ihv ihb
    | zeta _ _ ihv ihb =>
      rw [natSmallTranslate_inst, natSmallTranslate_inst]; exact .zeta ihv ihb
    | natLitDF _ _ ih =>
      rw [natSmallTranslate_natLitToConstructor] at ih ⊢
      have hNat : natSmallTranslate (.const natName []) = .const natName [] := by
        simp [natSmallTranslate, natName, natRecName, Lean4Lean.recName]
      rw [hNat] at ih ⊢
      exact .natLitDF natTheory_lookup_nat ih
    | strLitDF rev => cases rev
    | projDF grant => exact absurd grant natSmallTheory_no_proj
    | projBeta grant => exact absurd grant natSmallTheory_no_proj
    | structEta grant => exact absurd grant natSmallTheory_no_eta
    | unique rev _ _ _ ihx ihy ihg =>
      simp only [GenericPair.context, mapCtx_cdecl, natSmallTranslate_liftN] at ihg
      exact .unique rev ihx ihy ihg

/-- Forward transfer along `smallToLarge` directly yields sort inversion for `admitted natSmall`
from `NatShapeLogRel.nat_sort_inv`. -/
public theorem natSmall_sort_inv_via_transfer {U : Nat} {Γ : List LocalDecl} {l m : VLevel}
    (hctx : InertCtx natSmallTheory U Γ)
    (p : TypePath natSmallTheory U .safe Γ (.sort l) (.sort m)) : l ≈ m := by
  have toNatCtx : ∀ {Δ}, InertCtx natTheory U Δ → NatCtx U Δ := by
    intro Δ h
    induction h with
    | nil => exact .nil
    | cdecl _ hA ih => exact .cdecl ih hA
    | ldecl _ hA hv ih => exact .ldecl ih hA hv
  exact (smallToLarge U).transfer_sorts (fun h p => nat_sort_inv (toNatCtx h) p) hctx p

/-! ## 3. Machine-checked negative control: `piEqTheory ↪ cdEqTheory ⇄ oneConstTheory` -/

def constC : Name := Name.mkSimple "c"
def constD : Name := Name.mkSimple "d"

private theorem constC_ne_constD : constC ≠ constD := by
  intro h; exact absurd (congrArg (fun | .str _ s => s | _ => "") h) (by decide)

private theorem constD_ne_constC : constD ≠ constC := constC_ne_constD.symm

private theorem natName_ne_constC : natName ≠ constC := by
  intro h; exact absurd (congrArg (fun | .str _ s => s | _ => "") h) (by decide)

private theorem natName_ne_constD : natName ≠ constD := by
  intro h; exact absurd (congrArg (fun | .str _ s => s | _ => "") h) (by decide)

def cInfo : ConstInfo := .axiomInfo constC 0 (.sort (.succ .zero)) false
def dInfo : ConstInfo := .axiomInfo constD 0 (.sort (.succ .zero)) false

/-- Safe equation `(∀ _ : Prop, c) ≡ (∀ _ : Prop, d) : Type 0`. -/
def piEq : Equation where
  uvars := 0
  lhs := .forallE (.sort .zero) (.const constC [])
  rhs := .forallE (.sort .zero) (.const constD [])
  type := .sort (.succ .zero)
  isUnsafe := false

/-- Safe equation `c ≡ d : Type 0`. -/
def cdEq : Equation where
  uvars := 0
  lhs := .const constC []
  rhs := .const constD []
  type := .sort (.succ .zero)
  isUnsafe := false

def oneConstEnv : Env := Env.empty.extend cInfo
def cdEnv : Env := oneConstEnv.extend dInfo

def cdIndex (n : Name) : Option Features :=
  if n == constC then some { Revision.HistoryControls.plain with large := true } else none

/-- Inert single-constant `.v438` theory declaring `c : Type 0`. -/
def oneConstTheory : Theory where
  revision := .v438
  earlierGuard := .semEqZero
  env := oneConstEnv
  index _ := none
  registered _ _ := False

/-- Regular `.v438` theory declaring `c, d : Type 0` with the sole equation
`(∀ _ : Prop, c) ≡ (∀ _ : Prop, d) : Type 0`, without `c ≡ d`. -/
def piEqTheory : Theory where
  revision := .v438
  earlierGuard := .semEqZero
  env := cdEnv
  index := cdIndex
  registered o df := o = .recursor constC ∧ df = piEq

/-- Extension of `piEqTheory` adding `c ≡ d : Type 0`. -/
def cdEqTheory : Theory where
  revision := .v438
  earlierGuard := .semEqZero
  env := cdEnv
  index := cdIndex
  registered o df := o = .recursor constC ∧ (df = piEq ∨ df = cdEq)

theorem oneConstTheory_grows_cdEqTheory : Grows oneConstTheory cdEqTheory where
  revision := rfl
  projection := rfl
  names := Env.LE.extend (by
    change (if constD = constC then some cInfo else none) = none
    simp [constD_ne_constC])
  features _ _ h := by cases h
  equations _ _ h := h.elim

public theorem piEqTheory_grows_cdEqTheory : Grows piEqTheory cdEqTheory where
  revision := rfl
  projection := rfl
  names := Env.LE.refl _
  features _ _ h := h
  equations _ _ h := ⟨h.1, Or.inl h.2⟩

theorem oneConstTheory_visible_lookup {c : Name} {ci : ConstInfo}
    (h : oneConstTheory.visible.lookup c = some ci) : c = constC ∧ ci = cInfo := by
  change (oneConstEnv.lookup c).map ConstInfo.hideProof = some ci at h
  obtain ⟨raw, hit, rfl⟩ := Option.map_eq_some_iff.mp h
  change (if c = constC then some cInfo else none) = some raw at hit
  by_cases hc : c = constC
  · subst hc; simp at hit; subst hit; exact ⟨rfl, rfl⟩
  · simp [hc] at hit

theorem oneConstTheory_lookup_c : oneConstTheory.visible.lookup constC = some cInfo := by
  change ((if constC = constC then some cInfo else none).map ConstInfo.hideProof) = some cInfo
  simp [cInfo, ConstInfo.hideProof]

theorem cdEnv_visible_lookup {c : Name} {ci : ConstInfo}
    (h : cdEqTheory.visible.lookup c = some ci) :
    (c = constC ∧ ci = cInfo) ∨ (c = constD ∧ ci = dInfo) := by
  change (cdEnv.lookup c).map ConstInfo.hideProof = some ci at h
  obtain ⟨raw, hit, rfl⟩ := Option.map_eq_some_iff.mp h
  rcases Env.lookup_extend_cases hit with rfl | h1
  · change (if c = constD then some dInfo else oneConstEnv.lookup c) = some dInfo at hit
    by_cases hd : c = constD
    · exact Or.inr ⟨hd, rfl⟩
    · rw [ite_eq_right hd] at hit
      have : oneConstTheory.visible.lookup c = some dInfo.hideProof := by
        change (oneConstEnv.lookup c).map ConstInfo.hideProof = some dInfo.hideProof
        rw [hit]; rfl
      have hc := (oneConstTheory_visible_lookup this).2
      exact absurd (congrArg ConstInfo.name hc) constD_ne_constC
  · have : oneConstTheory.visible.lookup c = some raw.hideProof := by
      change (oneConstEnv.lookup c).map ConstInfo.hideProof = some raw.hideProof
      rw [h1]; rfl
    obtain ⟨rfl, hci⟩ := oneConstTheory_visible_lookup this
    exact Or.inl ⟨rfl, hci⟩

theorem cdEnv_lookup_c : cdEqTheory.visible.lookup constC = some cInfo := by
  change ((if constC = constD then some dInfo else if constC = constC then some cInfo else none).map
    ConstInfo.hideProof) = some cInfo
  simp [constC_ne_constD, cInfo, ConstInfo.hideProof]

theorem cdEnv_lookup_d : cdEqTheory.visible.lookup constD = some dInfo := by
  change ((if constD = constD then some dInfo else if constD = constC then some cInfo else none).map
    ConstInfo.hideProof) = some dInfo
  simp [dInfo, ConstInfo.hideProof]

theorem piEqTheory_visible_lookup {c : Name} {ci : ConstInfo}
    (h : piEqTheory.visible.lookup c = some ci) :
    (c = constC ∧ ci = cInfo) ∨ (c = constD ∧ ci = dInfo) :=
  cdEnv_visible_lookup h

theorem piEqTheory_equations_iff {df : Equation} :
    piEqTheory.equations df ↔ df = piEq := by
  constructor
  · rintro ⟨o, ⟨rfl, rfl⟩, _⟩; rfl
  · rintro rfl
    refine ⟨.recursor constC, ⟨rfl, rfl⟩, rfl, ?_⟩
    rw [Theory.revised_allow rfl]
    exact ⟨{ Revision.HistoryControls.plain with large := true }, by simp [piEqTheory, cdIndex], rfl⟩

theorem cdEqTheory_equations_iff {df : Equation} :
    cdEqTheory.equations df ↔ df = piEq ∨ df = cdEq := by
  constructor
  · rintro ⟨o, ⟨rfl, h⟩, _⟩; exact h
  · intro h
    refine ⟨.recursor constC, ⟨rfl, h⟩, rfl, ?_⟩
    rw [Theory.revised_allow rfl]
    exact ⟨{ Revision.HistoryControls.plain with large := true }, by simp [cdEqTheory, cdIndex], rfl⟩

theorem cdEqTheory_no_proj {n : Name} : ¬ cdEqTheory.allow Features.projections n = true := by
  intro h
  rw [Theory.revised_allow rfl] at h
  obtain ⟨a, ha, hp⟩ := h
  change cdIndex n = some a at ha; unfold cdIndex at ha
  cases hcmp : (n == constC) <;> simp [hcmp] at ha
  subst ha; cases hp

theorem cdEqTheory_no_eta {n : Name} : ¬ cdEqTheory.allow Features.eta n = true := by
  intro h
  rw [Theory.revised_allow rfl] at h
  obtain ⟨a, ha, hp⟩ := h
  change cdIndex n = some a at ha; unfold cdIndex at ha
  cases hcmp : (n == constC) <;> simp [hcmp] at ha
  subst ha; cases hp

theorem piEqTheory_no_proj {n : Name} : ¬ piEqTheory.allow Features.projections n = true :=
  cdEqTheory_no_proj

theorem piEqTheory_no_eta {n : Name} : ¬ piEqTheory.allow Features.eta n = true :=
  cdEqTheory_no_eta

theorem cdEqTheory_closed : EnvClosed cdEqTheory.visible cdEqTheory.equations where
  type_closed hit := by
    rcases cdEnv_visible_lookup hit with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial
  value_closed hit hval := by
    rcases cdEnv_visible_lookup hit with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hval
  eqn_closed law := by
    rcases cdEqTheory_equations_iff.1 law with rfl | rfl
    · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩
    · exact ⟨trivial, trivial, trivial⟩

theorem piEqTheory_closed : EnvClosed piEqTheory.visible piEqTheory.equations where
  type_closed hit := cdEqTheory_closed.type_closed hit
  value_closed hit hval := cdEqTheory_closed.value_closed hit hval
  eqn_closed law := by
    obtain rfl := piEqTheory_equations_iff.1 law
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

private theorem oneConstTheory_constC {U : Nat} {Γ : List LocalDecl} :
    Derives oneConstTheory U .safe Γ (.const constC []) (.const constC []) (.sort (.succ .zero)) := by
  have h := Derives.constDF (t := oneConstTheory) (U := U) (safety := .safe) (Γ := Γ)
    oneConstTheory_lookup_c (by decide) trivial (by intro _ h; cases h) (by intro _ h; cases h) rfl .nil
  simpa [cInfo, ConstInfo.type, Expr.instL, VLevel.inst] using h

private theorem cdEqTheory_constC {U : Nat} {Γ : List LocalDecl} :
    Derives cdEqTheory U .safe Γ (.const constC []) (.const constC []) (.sort (.succ .zero)) := by
  have h := Derives.constDF (t := cdEqTheory) (U := U) (safety := .safe) (Γ := Γ)
    cdEnv_lookup_c (by decide) trivial (by intro _ h; cases h) (by intro _ h; cases h) rfl .nil
  simpa [cInfo, ConstInfo.type, Expr.instL, VLevel.inst] using h

private theorem cdEqTheory_constD {U : Nat} {Γ : List LocalDecl} :
    Derives cdEqTheory U .safe Γ (.const constD []) (.const constD []) (.sort (.succ .zero)) := by
  have h := Derives.constDF (t := cdEqTheory) (U := U) (safety := .safe) (Γ := Γ)
    cdEnv_lookup_d (by decide) trivial (by intro _ h; cases h) (by intro _ h; cases h) rfl .nil
  simpa [dInfo, ConstInfo.type, Expr.instL, VLevel.inst] using h

private theorem piEqTheory_constC {U : Nat} {Γ : List LocalDecl} :
    Derives piEqTheory U .safe Γ (.const constC []) (.const constC []) (.sort (.succ .zero)) := by
  have h := Derives.constDF (t := piEqTheory) (U := U) (safety := .safe) (Γ := Γ)
    cdEnv_lookup_c (by decide) trivial (by intro _ h; cases h) (by intro _ h; cases h) rfl .nil
  simpa [cInfo, ConstInfo.type, Expr.instL, VLevel.inst] using h

private theorem piEqTheory_constD {U : Nat} {Γ : List LocalDecl} :
    Derives piEqTheory U .safe Γ (.const constD []) (.const constD []) (.sort (.succ .zero)) := by
  have h := Derives.constDF (t := piEqTheory) (U := U) (safety := .safe) (Γ := Γ)
    cdEnv_lookup_d (by decide) trivial (by intro _ h; cases h) (by intro _ h; cases h) rfl .nil
  simpa [dInfo, ConstInfo.type, Expr.instL, VLevel.inst] using h

theorem cdEqTheory_products : RevisionProducts.Signature cdEqTheory .safe where
  definition _ _ _ hit _ hval := by
    rcases cdEnv_visible_lookup hit with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hval
  equation _ law _ U ls _ hlen := by
    rcases cdEqTheory_equations_iff.1 law with rfl | rfl
    · cases ls with
      | cons _ _ => cases hlen
      | nil =>
        constructor
        · intro A B eq; cases eq
          exact ⟨⟨_, Derives.sortDF trivial trivial rfl⟩, ⟨_, cdEqTheory_constC⟩⟩
        · intro A B eq; cases eq
          exact ⟨⟨_, Derives.sortDF trivial trivial rfl⟩, ⟨_, cdEqTheory_constD⟩⟩
    · cases ls with
      | cons _ _ => cases hlen
      | nil => constructor <;> intro _ _ eq <;> cases eq

theorem piEqTheory_products : RevisionProducts.Signature piEqTheory .safe where
  definition _ _ _ hit _ hval := by
    rcases piEqTheory_visible_lookup hit with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hval
  equation _ law _ U ls _ hlen := by
    obtain rfl := piEqTheory_equations_iff.1 law
    cases ls with
    | cons _ _ => cases hlen
    | nil =>
      constructor
      · intro A B eq; cases eq
        exact ⟨⟨_, Derives.sortDF trivial trivial rfl⟩, ⟨_, piEqTheory_constC⟩⟩
      · intro A B eq; cases eq
        exact ⟨⟨_, Derives.sortDF trivial trivial rfl⟩, ⟨_, piEqTheory_constD⟩⟩

/-- `oneConstTheory` satisfies `InertTheory` (rank 0, bound 1). -/
public theorem oneConstTheory_inert : InertTheory oneConstTheory where
  revision := rfl
  closed := {
    type_closed := fun hit => by obtain ⟨_, rfl⟩ := oneConstTheory_visible_lookup hit; trivial
    value_closed := fun hit hval => by obtain ⟨_, rfl⟩ := oneConstTheory_visible_lookup hit; cases hval
    eqn_closed := fun ⟨_, h, _⟩ => h.elim
  }
  no_delta := fun {_ _} hit => by obtain ⟨_, rfl⟩ := oneConstTheory_visible_lookup hit; rfl
  no_proj n h := by
    rw [Theory.revised_allow rfl] at h; obtain ⟨_, ha, _⟩ := h; cases ha
  no_eta n h := by
    rw [Theory.revised_allow rfl] at h; obtain ⟨_, ha, _⟩ := h; cases ha
  no_equations _ := fun ⟨_, h, _⟩ => h.elim
  ranked := ⟨fun _ => 0, 1, fun {_ _} _ => Nat.zero_lt_one, fun {_ _ _ ls} hit _ _ len => by
    obtain ⟨_, rfl⟩ := oneConstTheory_visible_lookup hit
    cases ls with
    | cons _ _ => cases len
    | nil =>
      refine ⟨.succ (.succ .zero), ?_⟩
      simpa [cInfo, ConstInfo.type, Expr.instL, VLevel.inst] using
        Derives.sortDF (t := belowTheory oneConstTheory (fun _ => 0) 0) (U := _) (safety := .safe) (Γ := [])
          (l := .succ .zero) (l' := .succ .zero) trivial trivial rfl⟩

/-- Retraction mapping `d ↦ c` and keeping every other expression unchanged. -/
def collapseCD : Expr → Expr
  | .bvar i => .bvar i
  | .sort l => .sort l
  | .const c ls => if c = constD then .const constC ls else .const c ls
  | .app f a => .app (collapseCD f) (collapseCD a)
  | .lam A b => .lam (collapseCD A) (collapseCD b)
  | .forallE A B => .forallE (collapseCD A) (collapseCD B)
  | .letE A v b => .letE (collapseCD A) (collapseCD v) (collapseCD b)
  | .lit l => .lit l
  | .proj n i e => .proj n i (collapseCD e)

theorem collapseCD_liftN (e : Expr) (n k : Nat) :
    collapseCD (e.liftN n k) = (collapseCD e).liftN n k := by
  induction e generalizing k with
  | bvar | sort | lit => rfl
  | const c ls => simp only [Expr.liftN, collapseCD]; split <;> rfl
  | app _ _ ihf iha => simp [Expr.liftN, collapseCD, ihf, iha]
  | lam _ _ ihA ihb => simp [Expr.liftN, collapseCD, ihA, ihb]
  | forallE _ _ ihA ihB => simp [Expr.liftN, collapseCD, ihA, ihB]
  | letE _ _ _ ihA ihv ihb => simp [Expr.liftN, collapseCD, ihA, ihv, ihb]
  | proj _ _ _ ihe => simp [Expr.liftN, collapseCD, ihe]

theorem collapseCD_lift (e : Expr) : collapseCD e.lift = (collapseCD e).lift :=
  collapseCD_liftN e 1 0

theorem collapseCD_inst (e a : Expr) (k : Nat) :
    collapseCD (e.inst a k) = (collapseCD e).inst (collapseCD a) k := by
  induction e generalizing k with
  | bvar i =>
    simp only [Expr.inst, Expr.instVar, collapseCD]
    split
    · rfl
    · split
      · exact collapseCD_liftN a k 0
      · rfl
  | sort | lit => rfl
  | const c ls => simp only [Expr.inst, collapseCD]; split <;> rfl
  | app _ _ ihf iha => simp [Expr.inst, collapseCD, ihf, iha]
  | lam _ _ ihA ihb => simp [Expr.inst, collapseCD, ihA, ihb]
  | forallE _ _ ihA ihB => simp [Expr.inst, collapseCD, ihA, ihB]
  | letE _ _ _ ihA ihv ihb => simp [Expr.inst, collapseCD, ihA, ihv, ihb]
  | proj _ _ _ ihe => simp [Expr.inst, collapseCD, ihe]

theorem collapseCD_forward (U : Nat) :
    SortMorphism cdEqTheory oneConstTheory U collapseCD where
  map_sort _ := rfl
  map_forallE _ _ := rfl
  map_derives {Γ x y T} h := by
    induction h with
    | bvar hv => exact .bvar (localTyLookup_mapCtx collapseCD_lift hv)
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | sortDF wf₁ wf₂ eq => exact .sortDF wf₁ wf₂ eq
    | @constDF Γ c ci ls₁ ls₂ hit _ _ _ _ len heq =>
      rcases cdEnv_visible_lookup hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases ls₁ with
        | cons _ _ => cases len
        | nil =>
          cases heq
          simpa [collapseCD, constC, constD, cInfo, ConstInfo.type, Expr.instL, VLevel.inst] using
            (oneConstTheory_constC (U := U) (Γ := mapCtx collapseCD Γ))
      · cases ls₁ with
        | cons _ _ => cases len
        | nil =>
          cases heq
          simpa [collapseCD, constC, constD, dInfo, ConstInfo.type, Expr.instL, VLevel.inst] using
            (oneConstTheory_constC (U := U) (Γ := mapCtx collapseCD Γ))
    | appDF _ _ ihf iha => rw [collapseCD_inst]; exact .appDF ihf iha
    | lamDF _ _ ihA ihb => exact .lamDF ihA ihb
    | forallEDF _ _ ihA ihB => exact .forallEDF ihA ihB
    | defeqDF _ _ ihAB ihe => exact .defeqDF ihAB ihe
    | beta _ _ ihb iha => rw [collapseCD_inst, collapseCD_inst]; exact .beta ihb iha
    | eta _ ih => simp only [collapseCD, collapseCD_lift]; exact .eta ih
    | proofIrrel _ _ _ ihp ih₁ ih₂ => exact .proofIrrel ihp ih₁ ih₂
    | delta hit _ hval =>
      rcases cdEnv_visible_lookup hit with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hval
    | @extra Γ df ls law _ _ _ _ _ len =>
      have hc : Derives oneConstTheory U .safe (mapCtx collapseCD Γ)
          (.const constC []) (.const constC []) (.sort (.succ .zero)) := oneConstTheory_constC
      rcases cdEqTheory_equations_iff.1 law with rfl | rfl
      · cases ls with
        | cons _ _ => cases len
        | nil =>
          have h1 : collapseCD (piEq.lhs.instL []) = .forallE (.sort .zero) (.const constC []) := by
            simp [piEq, Expr.instL, VLevel.inst, collapseCD, constC, constD]
          have h2 : collapseCD (piEq.rhs.instL []) = .forallE (.sort .zero) (.const constC []) := by
            simp [piEq, Expr.instL, VLevel.inst, collapseCD, constC, constD]
          have h3 : collapseCD (piEq.type.instL []) = .sort (.succ .zero) := by
            simp [piEq, Expr.instL, VLevel.inst, collapseCD]
          rw [h1, h2, h3]
          have hpi := Derives.forallEDF
            (Derives.sortDF (t := oneConstTheory) (U := U) (safety := .safe) (Γ := mapCtx collapseCD Γ)
              (l := .zero) (l' := .zero) trivial trivial rfl)
            (hc.weak oneConstTheory_inert.closed _)
          exact Derives.defeqDF
            (Derives.sortDF (l := .imax (.succ .zero) (.succ .zero)) (l' := .succ .zero)
              ⟨trivial, trivial⟩ trivial (by funext _; simp [VLevel.eval, Lean.Nat.imax])) hpi
      · cases ls with
        | cons _ _ => cases len
        | nil => simpa [cdEq, Expr.instL, VLevel.inst, collapseCD, constC, constD] using hc
    | bvarZeta hv => exact .bvarZeta (localValLookup_mapCtx collapseCD_lift hv)
    | letDF _ _ _ ihA ihv ihb => rw [collapseCD_inst]; exact .letDF ihA ihv ihb
    | zeta _ _ ihv ihb => rw [collapseCD_inst, collapseCD_inst]; exact .zeta ihv ihb
    | natLitDF hit =>
      rcases cdEnv_visible_lookup hit with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 natName_ne_constC
      · exact absurd h1 natName_ne_constD
    | strLitDF rev => cases rev
    | projDF grant => exact absurd grant cdEqTheory_no_proj
    | projBeta grant => exact absurd grant cdEqTheory_no_proj
    | structEta grant => exact absurd grant cdEqTheory_no_eta
    | unique rev _ _ _ ihx ihy ihg =>
      simp only [GenericPair.context, mapCtx_cdecl, collapseCD_liftN] at ihg
      exact .unique rev ihx ihy ihg

private theorem cdEqTheory_cd_step {U : Nat} {Γ : List LocalDecl} :
    Derives cdEqTheory U .safe Γ (.const constC []) (.const constD []) (.sort (.succ .zero)) := by
  have h := Derives.extra (t := cdEqTheory) (U := U) (safety := .safe) (Γ := Γ) (df := cdEq) (ls := [])
    (cdEqTheory_equations_iff.2 (Or.inr rfl)) (by decide)
    (fun _ h => nomatch h) (fun _ h => nomatch h) trivial
    (fun _ h => nomatch h) rfl
  simpa [cdEq, Expr.instL, VLevel.inst] using h

private theorem cdEqTheory_pi_step {U : Nat} {Γ : List LocalDecl} :
    Derives cdEqTheory U .safe Γ
      (.forallE (.sort .zero) (.const constC [])) (.forallE (.sort .zero) (.const constD []))
      (.sort (.succ .zero)) := by
  have h := Derives.extra (t := cdEqTheory) (U := U) (safety := .safe) (Γ := Γ) (df := piEq) (ls := [])
    (cdEqTheory_equations_iff.2 (Or.inl rfl)) (by decide)
    ⟨trivial, fun _ h => nomatch h⟩ ⟨trivial, fun _ h => nomatch h⟩ trivial
    (fun _ h => nomatch h) rfl
  simpa [piEq, Expr.instL, VLevel.inst] using h

private theorem cdEqCtx_lookup_formed {U : Nat} {Γ : List LocalDecl}
    (hctx : InertCtx cdEqTheory U Γ) {i : Nat} {A : Expr} (h : LocalTyLookup Γ i A) :
    ∃ u, Derives cdEqTheory U .safe Γ A A (.sort u) := by
  induction hctx generalizing i A with
  | nil => cases h
  | cdecl _ hA ih =>
    cases h with
    | zeroC => exact ⟨_, hA.weak cdEqTheory_closed _⟩
    | succ h' => obtain ⟨u, hu⟩ := ih h'; exact ⟨u, hu.weak cdEqTheory_closed _⟩
  | ldecl _ hA _ ih =>
    cases h with
    | zeroL => exact ⟨_, hA.weak cdEqTheory_closed _⟩
    | succ h' => obtain ⟨u, hu⟩ := ih h'; exact ⟨u, hu.weak cdEqTheory_closed _⟩

private theorem cdEqCtx_values {U : Nat} {Γ : List LocalDecl} (hctx : InertCtx cdEqTheory U Γ) :
    RevisionProducts.Values cdEqTheory .safe U Γ := by
  induction hctx with
  | nil => intro _ _ _ h; cases h
  | cdecl _ _ ih => exact ih.extend cdEqTheory_closed _ (by nofun)
  | ldecl _ _ hv ih =>
    exact ih.extend cdEqTheory_closed _ (by
      intro _ _ eq; cases eq
      exact (RevisionProducts.endpoints cdEqTheory_closed cdEqTheory_products hv ih).1)

private theorem cdEqCtx_levelScope {U : Nat} {Γ : List LocalDecl} (hctx : InertCtx cdEqTheory U Γ) :
    ∀ d ∈ Γ, LocalDecl.LevelWF U d := by
  induction hctx with
  | nil => intro _ hm; cases hm
  | cdecl _ hA ih =>
    have hwf := ((hA.forget (fun _ => cdEqTheory_closed)).levelScope ih).1
    exact List.forall_mem_cons.mpr ⟨hwf, ih⟩
  | ldecl _ _ hv ih =>
    have hwf := (hv.forget (fun _ => cdEqTheory_closed)).levelScope ih
    exact List.forall_mem_cons.mpr ⟨⟨hwf.2.2, hwf.1⟩, ih⟩

private theorem cdEqCtx_validity {U : Nat} {Γ : List LocalDecl} {x y A : Expr}
    (h : Derives cdEqTheory U .safe Γ x y A) (hctx : InertCtx cdEqTheory U Γ) :
    ∃ u, Derives cdEqTheory U .safe Γ A A (.sort u) := by
  induction h with
  | bvar hv => exact cdEqCtx_lookup_formed hctx hv
  | bvarZeta hv => exact cdEqCtx_lookup_formed hctx (LocalValLookup.toTyLookup hv)
  | symm _ ih | eta _ ih => exact ih hctx
  | trans _ _ ih₁ _ => exact ih₁ hctx
  | sortDF wf _ _ => exact ⟨_, .sortDF wf wf rfl⟩
  | @constDF Γ c ci ls _ hit _ _ _ _ len _ =>
    rcases cdEnv_visible_lookup hit with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · cases ls with | cons _ _ => cases len | nil => exact ⟨_, .sortDF trivial trivial rfl⟩
    · cases ls with | cons _ _ => cases len | nil => exact ⟨_, .sortDF trivial trivial rfl⟩
  | appDF _ arg ihf _ =>
    obtain ⟨_, hPi⟩ := ihf hctx
    obtain ⟨_, _, hcod⟩ :=
      (RevisionProducts.endpoints cdEqTheory_closed cdEqTheory_products hPi (cdEqCtx_values hctx)).1 _ _ rfl
    exact ⟨_, hcod.inst_cdecl cdEqTheory_closed (arg.trans arg.symm)⟩
  | lamDF dom _ _ ihb =>
    have hA := dom.trans dom.symm
    obtain ⟨_, hB⟩ := ihb (.cdecl hctx hA)
    exact ⟨_, .forallEDF hA hB⟩
  | forallEDF dom body =>
    have hwf := ((Derives.forallEDF dom body).forget (fun _ => cdEqTheory_closed)).levelScope
      (cdEqCtx_levelScope hctx)
    exact ⟨_, .sortDF hwf.2.2 hwf.2.2 rfl⟩
  | defeqDF hAB _ => exact ⟨_, hAB.symm.trans hAB⟩
  | beta _ ha ihb iha =>
    obtain ⟨_, hA⟩ := iha hctx
    obtain ⟨_, hB⟩ := ihb (.cdecl hctx hA)
    exact ⟨_, hB.inst_cdecl cdEqTheory_closed ha⟩
  | proofIrrel hp _ _ => exact ⟨_, hp⟩
  | delta hit _ hval => rcases cdEnv_visible_lookup hit with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hval
  | @extra Γ df ls law _ _ _ _ _ len =>
    rcases cdEqTheory_equations_iff.1 law with rfl | rfl
    · cases ls with | cons _ _ => cases len | nil => exact ⟨_, .sortDF trivial trivial rfl⟩
    · cases ls with | cons _ _ => cases len | nil => exact ⟨_, .sortDF trivial trivial rfl⟩
  | letDF dom val _ _ _ ihb =>
    have hA := dom.trans dom.symm; have hv := val.trans val.symm
    obtain ⟨_, hB⟩ := ihb (.ldecl hctx hA hv)
    exact ⟨_, hB.inst_ldecl cdEqTheory_closed hv⟩
  | zeta val _ ihv ihb =>
    obtain ⟨_, hA⟩ := ihv hctx
    obtain ⟨_, hB⟩ := ihb (.ldecl hctx hA val)
    exact ⟨_, hB.inst_ldecl cdEqTheory_closed val⟩
  | natLitDF hit =>
    rcases cdEnv_visible_lookup hit with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 natName_ne_constC
    · exact absurd h1 natName_ne_constD
  | strLitDF rev => cases rev
  | projDF grant => exact absurd grant cdEqTheory_no_proj
  | projBeta grant => exact absurd grant cdEqTheory_no_proj
  | structEta grant => exact absurd grant cdEqTheory_no_eta
  | unique _ _ _ _ ihx _ _ => exact ihx hctx

private theorem cdEq_subst_self {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst} {x y T : Expr}
    (h : Derives cdEqTheory U .safe Γ x y T) (S : InertSubstSelf cdEqTheory U Γ₀ σ Γ) :
    Derives cdEqTheory U .safe Γ₀ (esubst σ x) (esubst σ y) (esubst σ T) := by
  induction h generalizing Γ₀ σ with
  | bvar hv => exact S.bvar hv
  | symm _ ih => exact (ih S).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ S).trans (ih₂ S)
  | sortDF wf₁ wf₂ eq => exact .sortDF wf₁ wf₂ eq
  | constDF hit safe scope wfl wfr len eq =>
    rw [closedN_esubst_zero ((cdEqTheory_closed.type_closed hit).instL _)]
    exact .constDF hit safe scope wfl wfr len eq
  | appDF _ _ ihf iha => rw [esubst_inst]; exact .appDF (ihf S) (iha S)
  | lamDF _ _ ihA ihb => exact .lamDF (ihA S) (ihb (S.lift_cdecl cdEqTheory_closed))
  | forallEDF _ _ ihA ihB => exact .forallEDF (ihA S) (ihB (S.lift_cdecl cdEqTheory_closed))
  | defeqDF _ _ ihT ihe => exact .defeqDF (ihT S) (ihe S)
  | beta _ _ ihb iha => rw [esubst_inst, esubst_inst]; exact .beta (ihb (S.lift_cdecl cdEqTheory_closed)) (iha S)
  | eta _ ih => simp only [esubst, lift_esubst]; exact .eta (ih S)
  | proofIrrel _ _ _ ihp ih₁ ih₂ => exact .proofIrrel (ihp S) (ih₁ S) (ih₂ S)
  | delta hit _ hval => rcases cdEnv_visible_lookup hit with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hval
  | extra law safe wfl wfr wft wfls len =>
    obtain ⟨cl, cr, ct⟩ := cdEqTheory_closed.eqn_closed law
    rw [closedN_esubst_zero (cl.instL _), closedN_esubst_zero (cr.instL _), closedN_esubst_zero (ct.instL _)]
    exact .extra law safe wfl wfr wft wfls len
  | bvarZeta hv => exact S.bvarZeta hv
  | letDF _ _ _ ihA ihv ihb => rw [esubst_inst]; exact .letDF (ihA S) (ihv S) (ihb (S.lift_ldecl cdEqTheory_closed))
  | zeta _ _ ihv ihb => rw [esubst_inst, esubst_inst]; exact .zeta (ihv S) (ihb (S.lift_ldecl cdEqTheory_closed))
  | natLitDF hit =>
    rcases cdEnv_visible_lookup hit with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 natName_ne_constC
    · exact absurd h1 natName_ne_constD
  | strLitDF rev => cases rev
  | projDF grant => exact absurd grant cdEqTheory_no_proj
  | projBeta grant => exact absurd grant cdEqTheory_no_proj
  | structEta grant => exact absurd grant cdEqTheory_no_eta
  | unique rev _ _ _ ihx ihy ihg =>
    have hg := ihg ((S.lift_cdecl cdEqTheory_closed).lift_cdecl cdEqTheory_closed)
    simp only [lift_esubst] at hg
    have hl2 : ∀ (e : Expr), esubst σ.lift.lift (e.liftN 2) = (esubst σ e).liftN 2 := by
      intro e
      have h1 := lift_esubst e σ; have h2 := lift_esubst e.lift σ.lift
      simpa [Expr.lift, Expr.liftN_liftN_merge] using h2.trans (congrArg Expr.lift h1)
    rw [hl2] at hg
    exact .unique rev (ihx S) (ihy S) hg

private theorem cdEq_change_ldecl_val {U : Nat} {Γ : List LocalDecl} {A v v' x y T : Expr}
    (hvv' : Derives cdEqTheory U .safe Γ v v' A)
    (h : Derives cdEqTheory U .safe (.ldecl A v :: Γ) x y T) :
    Derives cdEqTheory U .safe (.ldecl A v' :: Γ) x y T := by
  have S : InertSubstSelf cdEqTheory U (.ldecl A v' :: Γ) Subst.id (.ldecl A v :: Γ) := {
    bvar := by
      intro i B hb; rw [esubst_id]
      cases hb with
      | zeroL => exact .bvar .zeroL
      | succ hb' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvar hb').weak cdEqTheory_closed (.ldecl A v')
    bvarZeta := by
      intro i w B hv; rw [esubst_id, esubst_id]
      cases hv with
      | zero => exact (Derives.bvarZeta .zero).trans (hvv'.symm.weak cdEqTheory_closed _)
      | succ hv' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvarZeta hv').weak cdEqTheory_closed (.ldecl A v')
  }
  simpa [esubst_id] using cdEq_subst_self h S

private theorem cdEq_change_ldecl {U : Nat} {Γ : List LocalDecl} {A A' v v' x y T : Expr} {u : VLevel}
    (hAA' : Derives cdEqTheory U .safe Γ A A' (.sort u))
    (hvv' : Derives cdEqTheory U .safe Γ v v' A)
    (h : Derives cdEqTheory U .safe (.ldecl A v :: Γ) x y T) :
    Derives cdEqTheory U .safe (.ldecl A' v' :: Γ) x y T := by
  have S : InertSubstSelf cdEqTheory U (.ldecl A' v' :: Γ) Subst.id (.ldecl A v :: Γ) := {
    bvar := by
      intro i B hb; rw [esubst_id]
      cases hb with
      | zeroL => exact Derives.defeqDF (hAA'.symm.weak cdEqTheory_closed _) (.bvar .zeroL)
      | succ hb' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvar hb').weak cdEqTheory_closed (.ldecl A' v')
    bvarZeta := by
      intro i w B hv; rw [esubst_id, esubst_id]
      cases hv with
      | zero =>
        exact (Derives.defeqDF (hAA'.symm.weak cdEqTheory_closed _) (.bvarZeta .zero)).trans
          (hvv'.symm.weak cdEqTheory_closed _)
      | succ hv' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvarZeta hv').weak cdEqTheory_closed (.ldecl A' v')
  }
  simpa [esubst_id] using cdEq_subst_self h S

private theorem cdEq_lift1_inst0 (e : Expr) : (e.liftN 1 1).inst (.bvar 0) 0 = e := by
  have go : ∀ (e : Expr) (k : Nat), (e.liftN 1 (k + 1)).inst (.bvar 0) k = e := by
    intro e
    induction e with
    | bvar i =>
      intro k; simp only [Expr.liftN, Lean4Lean.liftVar, Expr.inst, Expr.instVar]
      by_cases h1 : i < k + 1
      · rw [ite_eq_left h1]
        by_cases h2 : i < k
        · simp [h2]
        · have hik : i = k := by omega
          subst hik; simp
      · rw [ite_eq_right h1]
        have hlt : ¬ 1 + i < k := by omega
        have hne : 1 + i ≠ k := by omega
        simp [hlt, hne]
    | sort | const | lit => intro _; rfl
    | app _ _ ih1 ih2 => intro k; simp [Expr.liftN, Expr.inst, ih1, ih2]
    | lam _ _ ih1 ih2 => intro k; simp [Expr.liftN, Expr.inst, ih1, ih2]
    | forallE _ _ ih1 ih2 => intro k; simp [Expr.liftN, Expr.inst, ih1, ih2]
    | letE _ _ _ ih1 ih2 ih3 => intro k; simp [Expr.liftN, Expr.inst, ih1, ih2, ih3]
    | proj _ _ _ ih1 => intro k; simp [Expr.liftN, Expr.inst, ih1]
  exact go e 0

private theorem collapseCD_esubst (σ : Subst) (e : Expr) :
    collapseCD (esubst σ e) = esubst (fun i => collapseCD (σ i)) (collapseCD e) := by
  have go : ∀ (e : Expr) (σ : Subst),
      collapseCD (esubst σ e) = esubst (fun i => collapseCD (σ i)) (collapseCD e) := by
    intro e
    induction e with
    | bvar i => intro _; rfl
    | sort l => intro _; rfl
    | lit l => intro _; rfl
    | const c ls => intro _; simp only [esubst, collapseCD]; split <;> rfl
    | app _ _ ih1 ih2 => intro σ; simp [esubst, collapseCD, ih1, ih2]
    | lam _ _ ih1 ih2 =>
      intro σ
      have hlift : (fun i => collapseCD (σ.lift i)) = Subst.lift (fun i => collapseCD (σ i)) := by
        funext i; cases i with
        | zero => rfl
        | succ j => exact collapseCD_lift (σ j)
      simp [esubst, collapseCD, ih1, ih2, hlift]
    | forallE _ _ ih1 ih2 =>
      intro σ
      have hlift : (fun i => collapseCD (σ.lift i)) = Subst.lift (fun i => collapseCD (σ i)) := by
        funext i; cases i with
        | zero => rfl
        | succ j => exact collapseCD_lift (σ j)
      simp [esubst, collapseCD, ih1, ih2, hlift]
    | letE _ _ _ ih1 ih2 ih3 =>
      intro σ
      have hlift : (fun i => collapseCD (σ.lift i)) = Subst.lift (fun i => collapseCD (σ i)) := by
        funext i; cases i with
        | zero => rfl
        | succ j => exact collapseCD_lift (σ j)
      simp [esubst, collapseCD, ih1, ih2, ih3, hlift]
    | proj _ _ _ ih1 => intro σ; simp [esubst, collapseCD, ih1]
  exact go e σ

private theorem cdEq_esubst_lift_fun (σ : Subst) (e : Expr) :
    esubst (fun i => (σ i).lift) e = (esubst σ e).lift := by
  rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero, esubst_comp]
  apply esubst_congr
  intro i
  rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero]

private theorem cdEq_subst_congr_of_self {U : Nat} {Γ₀ Γ : List LocalDecl} {σ : Subst}
    (hctx : InertCtx cdEqTheory U Γ) (S : InertSubstSelf cdEqTheory U Γ₀ σ Γ) :
    InertSubstCongr cdEqTheory U Γ₀ σ σ Γ where
  ctx := hctx
  left := S
  right := S
  congr h := cdEq_subst_self h S

private theorem cdEq_subst_congr_weak {U : Nat} {Γ₀ Γ : List LocalDecl} {σ σ' : Subst}
    (d : LocalDecl) (S : InertSubstCongr cdEqTheory U Γ₀ σ σ' Γ) :
    InertSubstCongr cdEqTheory U (d :: Γ₀) (fun i => (σ i).lift) (fun i => (σ' i).lift) Γ where
  ctx := S.ctx
  left := {
    bvar h := by rw [cdEq_esubst_lift_fun]; exact (S.left.bvar h).weak cdEqTheory_closed d
    bvarZeta h := by
      rw [cdEq_esubst_lift_fun, cdEq_esubst_lift_fun]
      exact (S.left.bvarZeta h).weak cdEqTheory_closed d
  }
  right := {
    bvar h := by rw [cdEq_esubst_lift_fun]; exact (S.right.bvar h).weak cdEqTheory_closed d
    bvarZeta h := by
      rw [cdEq_esubst_lift_fun, cdEq_esubst_lift_fun]
      exact (S.right.bvarZeta h).weak cdEqTheory_closed d
  }
  congr h := by
    rw [cdEq_esubst_lift_fun, cdEq_esubst_lift_fun, cdEq_esubst_lift_fun]
    exact (S.congr h).weak cdEqTheory_closed d

private theorem cdEq_subst_congr_cons_cdecl {U : Nat} {Γ₀ Γ : List LocalDecl} {σ σ' : Subst}
    {A a a' : Expr} {u : VLevel}
    (S : InertSubstCongr cdEqTheory U Γ₀ σ σ' Γ)
    (hA : Derives cdEqTheory U .safe Γ A A (.sort u))
    (ha : Derives cdEqTheory U .safe Γ₀ a a' (esubst σ A)) :
    InertSubstCongr cdEqTheory U Γ₀ (σ.cons a) (σ'.cons a') (.cdecl A :: Γ) := by
  have hctx' : InertCtx cdEqTheory U (.cdecl A :: Γ) := .cdecl S.ctx hA
  have hA_eq : Derives cdEqTheory U .safe Γ₀ (esubst σ A) (esubst σ' A) (.sort u) := S.congr hA
  have Sl' : InertSubstSelf cdEqTheory U Γ₀ (σ.cons a) (.cdecl A :: Γ) :=
    S.left.cons_cdecl (ha.trans ha.symm)
  have Sr' : InertSubstSelf cdEqTheory U Γ₀ (σ'.cons a') (.cdecl A :: Γ) :=
    S.right.cons_cdecl (Derives.defeqDF hA_eq (ha.symm.trans ha))
  refine ⟨hctx', Sl', Sr', fun {e₁ e₂ T} h => ?_⟩
  obtain ⟨v, hT⟩ := cdEqCtx_validity h hctx'
  have h1 := cdEq_subst_self h Sl'
  have he₂_l := cdEq_subst_self (h.symm.trans h) (S.left.lift_cdecl cdEqTheory_closed)
  have he₂_r := cdEq_subst_self (h.symm.trans h) (S.right.lift_cdecl cdEqTheory_closed)
  have hT_l := cdEq_subst_self hT (S.left.lift_cdecl cdEqTheory_closed)
  have hT_r := cdEq_subst_self hT (S.right.lift_cdecl cdEqTheory_closed)
  have h2 : Derives cdEqTheory U .safe Γ₀ (esubst (σ.cons a) e₂) (esubst (σ.cons a') e₂)
      (esubst (σ.cons a) T) := by
    rw [← inst_lift_cons, ← inst_lift_cons, ← inst_lift_cons]
    exact InertDerives.inst_congr (hA_eq.trans hA_eq.symm) ha he₂_l hT_l
  have hT_a_a' := InertDerives.inst_congr_type (hA_eq.trans hA_eq.symm) ha hT_l
  have ha'_l := ha.symm.trans ha
  have ha'_r := Derives.defeqDF hA_eq ha'_l
  have hT_lam := S.congr (Derives.lamDF hA hT)
  have hT_a'_eq : Derives cdEqTheory U .safe Γ₀ ((esubst σ.lift T).inst a')
      ((esubst σ'.lift T).inst a') (.sort v) := by
    have happ : Derives cdEqTheory U .safe Γ₀
        (.app (.lam (esubst σ A) (esubst σ.lift T)) a')
        (.app (.lam (esubst σ' A) (esubst σ'.lift T)) a') (.sort v) := by
      simpa [esubst, Expr.inst] using Derives.appDF hT_lam ha'_l
    have hbL : Derives cdEqTheory U .safe Γ₀
        (.app (.lam (esubst σ A) (esubst σ.lift T)) a') ((esubst σ.lift T).inst a') (.sort v) := by
      simpa [esubst, Expr.inst] using Derives.beta hT_l ha'_l
    have hbR : Derives cdEqTheory U .safe Γ₀
        (.app (.lam (esubst σ' A) (esubst σ'.lift T)) a') ((esubst σ'.lift T).inst a') (.sort v) := by
      simpa [esubst, Expr.inst] using Derives.beta hT_r ha'_r
    exact hbL.symm.trans (happ.trans hbR)
  have he_lam := S.congr (Derives.lamDF hA (h.symm.trans h))
  have h3 : Derives cdEqTheory U .safe Γ₀ (esubst (σ.cons a') e₂) (esubst (σ'.cons a') e₂)
      (esubst (σ.cons a) T) := by
    rw [← inst_lift_cons, ← inst_lift_cons, ← inst_lift_cons]
    have happ := Derives.appDF he_lam ha'_l
    have hbL := Derives.beta he₂_l ha'_l
    have hbR := Derives.defeqDF hT_a'_eq.symm (Derives.beta he₂_r ha'_r)
    exact Derives.defeqDF hT_a_a'.symm (hbL.symm.trans (happ.trans hbR))
  exact h1.trans (h2.trans h3)

private theorem cdEq_subst_congr_lift_cdecl {U : Nat} {Γ₀ Γ : List LocalDecl} {σ σ' : Subst}
    {A : Expr} {u : VLevel}
    (S : InertSubstCongr cdEqTheory U Γ₀ σ σ' Γ) (hA : Derives cdEqTheory U .safe Γ A A (.sort u)) :
    InertSubstCongr cdEqTheory U (.cdecl (esubst σ A) :: Γ₀) σ.lift σ'.lift (.cdecl A :: Γ) := by
  have h1 : σ.lift = Subst.cons (fun i => (σ i).lift) (.bvar 0) := by funext i; cases i <;> rfl
  have h2 : σ'.lift = Subst.cons (fun i => (σ' i).lift) (.bvar 0) := by funext i; cases i <;> rfl
  rw [h1, h2]
  refine cdEq_subst_congr_cons_cdecl (cdEq_subst_congr_weak (.cdecl (esubst σ A)) S) hA ?_
  rw [cdEq_esubst_lift_fun]; exact Derives.bvar .zeroC

private theorem cdEq_inst_congr_type_ldecl {U : Nat} {Γ : List LocalDecl}
    {A v v' B : Expr} {uA w : VLevel}
    (hA : Derives cdEqTheory U .safe Γ A A (.sort uA))
    (hv : Derives cdEqTheory U .safe Γ v v' A)
    (hB : Derives cdEqTheory U .safe (.ldecl A v :: Γ) B B (.sort w)) :
    Derives cdEqTheory U .safe Γ (B.inst v) (B.inst v') (.sort w) := by
  have hl : Derives cdEqTheory U .safe Γ (.letE A v B) (.letE A v' B) (.sort w) := by
    simpa [Expr.inst] using Derives.letDF hA hv hB
  have hz1 : Derives cdEqTheory U .safe Γ (.letE A v B) (B.inst v) (.sort w) := by
    simpa [Expr.inst] using Derives.zeta (hv.trans hv.symm) hB
  have hz2 : Derives cdEqTheory U .safe Γ (.letE A v' B) (B.inst v') (.sort w) := by
    simpa [Expr.inst] using Derives.zeta (hv.symm.trans hv) (cdEq_change_ldecl_val hv hB)
  exact hz1.symm.trans (hl.trans hz2)

private theorem cdEq_subst_congr_cons_ldecl_id {U : Nat} {Γ : List LocalDecl}
    {A v v' : Expr} {u : VLevel}
    (hctx : InertCtx cdEqTheory U Γ)
    (hA : Derives cdEqTheory U .safe Γ A A (.sort u))
    (hv : Derives cdEqTheory U .safe Γ v v' A) :
    InertSubstCongr cdEqTheory U Γ (Subst.cons Subst.id v) (Subst.cons Subst.id v') (.ldecl A v :: Γ) := by
  have hctx' : InertCtx cdEqTheory U (.ldecl A v :: Γ) := .ldecl hctx hA (hv.trans hv.symm)
  have Sl : InertSubstSelf cdEqTheory U Γ (Subst.cons Subst.id v) (.ldecl A v :: Γ) :=
    InertSubstSelf.id.cons_ldecl (by simpa [esubst_id] using hv.trans hv.symm)
  have Sr : InertSubstSelf cdEqTheory U Γ (Subst.cons Subst.id v') (.ldecl A v :: Γ) :=
    InertSubstSelf.id.cons_ldecl (by simpa [esubst_id] using hv.symm)
  refine ⟨hctx', Sl, Sr, fun {e₁ e₂ T} h => ?_⟩
  obtain ⟨w, hT⟩ := cdEqCtx_validity h hctx'
  have heq_v : ∀ e : Expr, esubst (Subst.cons Subst.id v) e = e.inst v := fun e => by
    rw [inst_eq_esubst, Subst.liftAt_zero]
  have heq_v' : ∀ e : Expr, esubst (Subst.cons Subst.id v') e = e.inst v' := fun e => by
    rw [inst_eq_esubst, Subst.liftAt_zero]
  rw [heq_v, heq_v', heq_v]
  have h1 := h.inst_ldecl cdEqTheory_closed (hv.trans hv.symm)
  have he2 := h.symm.trans h
  have hl := Derives.letDF hA hv he2
  have hz1 := Derives.zeta (hv.trans hv.symm) he2
  have hz2 := Derives.defeqDF (cdEq_inst_congr_type_ldecl hA hv hT).symm
    (Derives.zeta (hv.symm.trans hv) (cdEq_change_ldecl_val hv he2))
  exact h1.trans (hz1.symm.trans (hl.trans hz2))

/-- Structurally recursive retraction invariant on nested dependent-product endpoints. -/
private def RetractEndpoints (U : Nat) : List LocalDecl → Expr → Prop
  | Γ, .forallE A B =>
      (∃ u, Derives cdEqTheory U .safe Γ A (collapseCD A) (.sort u)) ∧
      RetractEndpoints U Γ A ∧
      (∃ v, Derives cdEqTheory U .safe (.cdecl A :: Γ) B (collapseCD B) (.sort v)) ∧
      RetractEndpoints U (.cdecl A :: Γ) B
  | _, _ => True

private theorem RetractEndpoints.subst_bvar {U : Nat} {e : Expr} :
    ∀ {Γ₀ Γ : List LocalDecl} {σ : Subst},
      (∀ i, ∃ j, σ i = .bvar j) →
      InertSubstCongr cdEqTheory U Γ₀ σ σ Γ →
      RetractEndpoints U Γ e →
      RetractEndpoints U Γ₀ (esubst σ e) := by
  induction e with
  | bvar i =>
    intro Γ₀ Γ σ hbv _ _
    obtain ⟨j, hj⟩ := hbv i
    simp [esubst, hj, RetractEndpoints]
  | forallE A B ihA ihB =>
    intro Γ₀ Γ σ hbv S ⟨⟨u, hA_r⟩, hA_ep, ⟨v, hB_r⟩, hB_ep⟩
    have hσ_col : (fun i => collapseCD (σ i)) = σ := by
      funext i; obtain ⟨j, hj⟩ := hbv i; rw [hj]; rfl
    have hbv_lift : ∀ i, ∃ j, σ.lift i = .bvar j := by
      intro i; cases i with
      | zero => exact ⟨0, rfl⟩
      | succ k => obtain ⟨j, hj⟩ := hbv k; exact ⟨j + 1, by simp [Subst.lift, hj, Expr.lift, Expr.liftN, Lean4Lean.liftVar, Nat.add_comm]⟩
    have hA' : Derives cdEqTheory U .safe Γ₀ (esubst σ A) (collapseCD (esubst σ A)) (.sort u) := by
      rw [collapseCD_esubst, hσ_col]; exact S.congr hA_r
    have S' := cdEq_subst_congr_lift_cdecl S (hA_r.trans hA_r.symm)
    have hσl_col : (fun i => collapseCD (σ.lift i)) = σ.lift := by
      funext i; obtain ⟨j, hj⟩ := hbv_lift i; rw [hj]; rfl
    have hB' : Derives cdEqTheory U .safe (.cdecl (esubst σ A) :: Γ₀)
        (esubst σ.lift B) (collapseCD (esubst σ.lift B)) (.sort v) := by
      rw [collapseCD_esubst, hσl_col]; exact S'.congr hB_r
    exact ⟨⟨u, hA'⟩, ihA hbv S hA_ep, ⟨v, hB'⟩, ihB hbv_lift S' hB_ep⟩
  | sort | const | app | lam | letE | lit | proj => intro _ _ _ _ _ _; trivial

private theorem RetractEndpoints.weak {U : Nat} {Γ : List LocalDecl} {e : Expr}
    (hctx : InertCtx cdEqTheory U Γ) (h : RetractEndpoints U Γ e) (d : LocalDecl) :
    RetractEndpoints U (d :: Γ) e.lift := by
  let σ : Subst := fun i => .bvar (i + 1)
  have hσ : ∀ x : Expr, esubst σ x = x.lift := fun x => by
    rw [Expr.lift, liftN_eq_esubst, Subst.liftAt_zero]
    apply esubst_congr; intro i; simp [σ, Subst.shift]
  have S : InertSubstSelf cdEqTheory U (d :: Γ) σ Γ := {
    bvar := fun hb => by
      rw [hσ]
      simpa [σ, Expr.lift, Expr.liftN, Lean4Lean.liftVar, Nat.add_comm] using
        (Derives.bvar hb).weak cdEqTheory_closed d
    bvarZeta := fun hv => by
      rw [hσ, hσ]
      simpa [σ, Expr.lift, Expr.liftN, Lean4Lean.liftVar, Nat.add_comm] using
        (Derives.bvarZeta hv).weak cdEqTheory_closed d
  }
  rw [← hσ]
  exact RetractEndpoints.subst_bvar (fun i => ⟨i + 1, rfl⟩) (cdEq_subst_congr_of_self hctx S) h

private theorem RetractEndpoints.change_cdecl {U : Nat} {Γ : List LocalDecl} {A A' e : Expr} {u : VLevel}
    (hctx : InertCtx cdEqTheory U Γ) (hAA' : Derives cdEqTheory U .safe Γ A A' (.sort u))
    (h : RetractEndpoints U (.cdecl A :: Γ) e) : RetractEndpoints U (.cdecl A' :: Γ) e := by
  have S : InertSubstSelf cdEqTheory U (.cdecl A' :: Γ) Subst.id (.cdecl A :: Γ) := {
    bvar := by
      intro i C hb; rw [esubst_id]
      cases hb with
      | zeroC => exact Derives.defeqDF (hAA'.symm.weak cdEqTheory_closed _) (.bvar .zeroC)
      | succ hb' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvar hb').weak cdEqTheory_closed (.cdecl A')
    bvarZeta := by
      intro i w C hv; rw [esubst_id, esubst_id]
      cases hv with
      | succ hv' =>
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          (Derives.bvarZeta hv').weak cdEqTheory_closed (.cdecl A')
  }
  have h' := RetractEndpoints.subst_bvar (fun i => ⟨i, rfl⟩)
    (cdEq_subst_congr_of_self (.cdecl hctx (hAA'.trans hAA'.symm)) S) h
  change RetractEndpoints U (.cdecl A' :: Γ) (esubst Subst.id e) at h'
  rwa [esubst_id] at h'

private theorem RetractEndpoints.subst {U : Nat} {e : Expr} :
    ∀ {Γ₀ Γ : List LocalDecl} {σ : Subst},
      InertCtx cdEqTheory U Γ₀ →
      InertSubstCongr cdEqTheory U Γ₀ σ (fun i => collapseCD (σ i)) Γ →
      (∀ i, RetractEndpoints U Γ₀ (σ i)) →
      RetractEndpoints U Γ e →
      RetractEndpoints U Γ₀ (esubst σ e) := by
  induction e with
  | bvar i => intro _ _ _ _ _ hσ_ep _; exact hσ_ep i
  | forallE A B ihA ihB =>
    intro Γ₀ Γ σ hctx₀ S hσ_ep ⟨⟨u, hA_r⟩, hA_ep, ⟨v, hB_r⟩, hB_ep⟩
    have hA' : Derives cdEqTheory U .safe Γ₀ (esubst σ A) (collapseCD (esubst σ A)) (.sort u) := by
      rw [collapseCD_esubst]; exact S.congr hA_r
    have hσ_lift_col : (fun i => collapseCD (σ.lift i)) = Subst.lift (fun i => collapseCD (σ i)) := by
      funext i; cases i with
      | zero => rfl
      | succ j => exact collapseCD_lift (σ j)
    have S' : InertSubstCongr cdEqTheory U (.cdecl (esubst σ A) :: Γ₀)
        σ.lift (fun i => collapseCD (σ.lift i)) (.cdecl A :: Γ) := by
      rw [hσ_lift_col]; exact cdEq_subst_congr_lift_cdecl S (hA_r.trans hA_r.symm)
    have hB' : Derives cdEqTheory U .safe (.cdecl (esubst σ A) :: Γ₀)
        (esubst σ.lift B) (collapseCD (esubst σ.lift B)) (.sort v) := by
      rw [collapseCD_esubst]; exact S'.congr hB_r
    have hσ_lift_ep : ∀ i, RetractEndpoints U (.cdecl (esubst σ A) :: Γ₀) (σ.lift i) := by
      intro i; cases i with
      | zero => trivial
      | succ j => exact (hσ_ep j).weak hctx₀ (.cdecl (esubst σ A))
    exact ⟨⟨u, hA'⟩, ihA hctx₀ S hσ_ep hA_ep, ⟨v, hB'⟩,
      ihB (.cdecl hctx₀ (hA'.trans hA'.symm)) S' hσ_lift_ep hB_ep⟩
  | sort | const | app | lam | letE | lit | proj => intro _ _ _ _ _ _ _; trivial

private theorem RetractEndpoints.inst_cdecl {U : Nat} {Γ : List LocalDecl} {A a b : Expr} {uA : VLevel}
    (hctx : InertCtx cdEqTheory U Γ)
    (hA : Derives cdEqTheory U .safe Γ A A (.sort uA))
    (ha1 : Derives cdEqTheory U .safe Γ a (collapseCD a) A)
    (ha_ep : RetractEndpoints U Γ a)
    (hb_ep : RetractEndpoints U (.cdecl A :: Γ) b) :
    RetractEndpoints U Γ (b.inst a) := by
  have S0 := cdEq_subst_congr_of_self hctx (InertSubstSelf.id (t := cdEqTheory) (U := U) (Γ := Γ))
  have S1 := cdEq_subst_congr_cons_cdecl S0 hA (by simpa [esubst_id] using ha1)
  have hcol : (fun i => collapseCD (Subst.cons Subst.id a i)) = Subst.cons Subst.id (collapseCD a) := by
    funext i; cases i <;> rfl
  have hσ_ep : ∀ i, RetractEndpoints U Γ (Subst.cons Subst.id a i) := by
    intro i; cases i with | zero => exact ha_ep | succ _ => trivial
  rw [inst_eq_esubst, Subst.liftAt_zero]
  exact RetractEndpoints.subst hctx (hcol ▸ S1) hσ_ep hb_ep

private theorem RetractEndpoints.inst_ldecl {U : Nat} {Γ : List LocalDecl} {A v b : Expr} {uA : VLevel}
    (hctx : InertCtx cdEqTheory U Γ)
    (hA : Derives cdEqTheory U .safe Γ A A (.sort uA))
    (hv1 : Derives cdEqTheory U .safe Γ v (collapseCD v) A)
    (hv_ep : RetractEndpoints U Γ v)
    (hb_ep : RetractEndpoints U (.ldecl A v :: Γ) b) :
    RetractEndpoints U Γ (b.inst v) := by
  have S1 := cdEq_subst_congr_cons_ldecl_id hctx hA hv1
  have hcol : (fun i => collapseCD (Subst.cons Subst.id v i)) = Subst.cons Subst.id (collapseCD v) := by
    funext i; cases i <;> rfl
  have hσ_ep : ∀ i, RetractEndpoints U Γ (Subst.cons Subst.id v i) := by
    intro i; cases i with | zero => exact hv_ep | succ _ => trivial
  rw [inst_eq_esubst, Subst.liftAt_zero]
  exact RetractEndpoints.subst hctx (hcol ▸ S1) hσ_ep hb_ep

private theorem cdEq_retract_aux {U : Nat} {Γ : List LocalDecl} {x y T : Expr}
    (h : Derives cdEqTheory U .safe Γ x y T) :
    InertCtx cdEqTheory U Γ →
    (∀ {i A}, LocalTyLookup Γ i A →
      (∃ u, Derives cdEqTheory U .safe Γ A (collapseCD A) (.sort u)) ∧ RetractEndpoints U Γ A) →
    (∀ {i v A}, LocalValLookup Γ i v A →
      Derives cdEqTheory U .safe Γ v (collapseCD v) A ∧ RetractEndpoints U Γ v) →
    Derives cdEqTheory U .safe Γ x (collapseCD x) T ∧
    Derives cdEqTheory U .safe Γ y (collapseCD y) T ∧
    RetractEndpoints U Γ x ∧
    RetractEndpoints U Γ y ∧
    (∃ u, Derives cdEqTheory U .safe Γ T (collapseCD T) (.sort u)) ∧
    RetractEndpoints U Γ T := by
  induction h with
  | bvar hv =>
    intro _ hty _
    obtain ⟨hTr, hTep⟩ := hty hv
    exact ⟨.bvar hv, .bvar hv, trivial, trivial, hTr, hTep⟩
  | bvarZeta hv =>
    intro _ hty hval
    obtain ⟨hTr, hTep⟩ := hty (LocalValLookup.toTyLookup hv)
    obtain ⟨hvr, hvep⟩ := hval hv
    exact ⟨(Derives.bvarZeta hv).trans (Derives.bvarZeta hv).symm, hvr, trivial, hvep, hTr, hTep⟩
  | symm _ ih =>
    intro hctx hty hval
    obtain ⟨h1, h2, e1, e2, hTr, hTep⟩ := ih hctx hty hval
    exact ⟨h2, h1, e2, e1, hTr, hTep⟩
  | trans _ _ ih₁ ih₂ =>
    intro hctx hty hval
    obtain ⟨h1, _, e1, _, hTr, hTep⟩ := ih₁ hctx hty hval
    obtain ⟨_, h2, _, e2, _, _⟩ := ih₂ hctx hty hval
    exact ⟨h1, h2, e1, e2, hTr, hTep⟩
  | @sortDF Γ l₁ l₂ wf₁ wf₂ eq =>
    intro _ _ _
    have hsucc_eq : Derives cdEqTheory U .safe Γ (.sort l₂.succ) (.sort l₁.succ) (.sort l₂.succ.succ) :=
      Derives.sortDF wf₂ wf₁ (funext fun e => congrArg Nat.succ (congrFun eq.symm e))
    exact ⟨.sortDF wf₁ wf₁ rfl, Derives.defeqDF hsucc_eq (.sortDF wf₂ wf₂ rfl),
      trivial, trivial, ⟨_, .sortDF wf₁ wf₁ rfl⟩, trivial⟩
  | @constDF Γ c ci ls₁ ls₂ hit _ _ _ _ len heq =>
    intro _ _ _
    rcases cdEnv_visible_lookup hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases ls₁ with
      | cons _ _ => cases len
      | nil =>
        cases heq
        refine ⟨by simpa [collapseCD, constC, constD, cInfo, ConstInfo.type, Expr.instL, VLevel.inst] using (cdEqTheory_constC (U := U) (Γ := Γ)),
          by simpa [collapseCD, constC, constD, cInfo, ConstInfo.type, Expr.instL, VLevel.inst] using (cdEqTheory_constC (U := U) (Γ := Γ)),
          trivial, trivial,
          ⟨_, by simpa [collapseCD, cInfo, ConstInfo.type, Expr.instL, VLevel.inst] using
            Derives.sortDF (t := cdEqTheory) (U := U) (safety := .safe) (Γ := Γ) (l := .succ .zero) (l' := .succ .zero) trivial trivial rfl⟩,
          by simp [cInfo, ConstInfo.type, Expr.instL, VLevel.inst, RetractEndpoints]⟩
    · cases ls₁ with
      | cons _ _ => cases len
      | nil =>
        cases heq
        refine ⟨by simpa [collapseCD, constC, constD, dInfo, ConstInfo.type, Expr.instL, VLevel.inst] using (cdEqTheory_cd_step (U := U) (Γ := Γ)).symm,
          by simpa [collapseCD, constC, constD, dInfo, ConstInfo.type, Expr.instL, VLevel.inst] using (cdEqTheory_cd_step (U := U) (Γ := Γ)).symm,
          trivial, trivial,
          ⟨_, by simpa [collapseCD, dInfo, ConstInfo.type, Expr.instL, VLevel.inst] using
            Derives.sortDF (t := cdEqTheory) (U := U) (safety := .safe) (Γ := Γ) (l := .succ .zero) (l' := .succ .zero) trivial trivial rfl⟩,
          by simp [dInfo, ConstInfo.type, Expr.instL, VLevel.inst, RetractEndpoints]⟩
  | @appDF Γ f f' a a' A B hf ha ihf iha =>
    intro hctx hty hval
    obtain ⟨hf1, hf2, _, _, _, hPi_ep⟩ := ihf hctx hty hval
    obtain ⟨ha1, ha2, ha_ep, _, _, _⟩ := iha hctx hty hval
    obtain ⟨⟨uA, hA_r⟩, _, ⟨vB, hB_r⟩, hB_ep⟩ := hPi_ep
    have hA := hA_r.trans hA_r.symm
    have hB := hB_r.trans hB_r.symm
    have hBa : Derives cdEqTheory U .safe Γ (B.inst a) (B.inst a') (.sort vB) :=
      InertDerives.inst_congr_type hA ha hB
    have hBa_r : Derives cdEqTheory U .safe Γ (B.inst a) (collapseCD (B.inst a)) (.sort vB) := by
      rw [collapseCD_inst]
      exact (hB_r.inst_cdecl cdEqTheory_closed (ha.trans ha.symm)).trans
        (InertDerives.inst_congr_type hA ha1 (hB_r.symm.trans hB_r))
    exact ⟨Derives.appDF hf1 ha1, Derives.defeqDF hBa.symm (Derives.appDF hf2 ha2),
      trivial, trivial, ⟨vB, hBa_r⟩, RetractEndpoints.inst_cdecl hctx hA ha1 ha_ep hB_ep⟩
  | @lamDF Γ A A' u b b' B hA hb ihA ihb =>
    intro hctx hty hval
    obtain ⟨hA1, hA2, hA_ep, _, _, _⟩ := ihA hctx hty hval
    have hAl := hA.trans hA.symm
    have hctxA : InertCtx cdEqTheory U (.cdecl A :: Γ) := .cdecl hctx hAl
    have htyA : ∀ {i T}, LocalTyLookup (.cdecl A :: Γ) i T →
        (∃ w, Derives cdEqTheory U .safe (.cdecl A :: Γ) T (collapseCD T) (.sort w)) ∧
        RetractEndpoints U (.cdecl A :: Γ) T := by
      intro i T hlk; cases hlk with
      | zeroC => exact ⟨⟨u, by rw [collapseCD_lift]; exact hA1.weak cdEqTheory_closed _⟩, hA_ep.weak hctx _⟩
      | succ hlk' =>
        obtain ⟨⟨w, hw⟩, hep⟩ := hty hlk'
        exact ⟨⟨w, by rw [collapseCD_lift]; exact hw.weak cdEqTheory_closed _⟩, hep.weak hctx _⟩
    have hvalA : ∀ {i v T}, LocalValLookup (.cdecl A :: Γ) i v T →
        Derives cdEqTheory U .safe (.cdecl A :: Γ) v (collapseCD v) T ∧ RetractEndpoints U (.cdecl A :: Γ) v := by
      intro i v T hv; cases hv with
      | succ hv' =>
        obtain ⟨h1, hep⟩ := hval hv'
        exact ⟨by rw [collapseCD_lift]; exact h1.weak cdEqTheory_closed _, hep.weak hctx _⟩
    obtain ⟨hb1, hb2, _, _, ⟨vB, hB_r⟩, hB_ep⟩ := ihb hctxA htyA hvalA
    have hB' := (TypePath.one hA).change_cdecl cdEqTheory_closed (hB_r.trans hB_r.symm)
    have hlam2 := Derives.lamDF hA2 ((TypePath.one hA).change_cdecl cdEqTheory_closed hb2)
    exact ⟨Derives.lamDF hA1 hb1, Derives.defeqDF (Derives.forallEDF hA.symm hB') hlam2,
      trivial, trivial, ⟨_, Derives.forallEDF hA1 hB_r⟩, ⟨⟨u, hA1⟩, hA_ep, ⟨vB, hB_r⟩, hB_ep⟩⟩
  | @forallEDF Γ A A' u B B' v hA hB ihA ihB =>
    intro hctx hty hval
    obtain ⟨hA1, hA2, hA_ep, hA'_ep, _, _⟩ := ihA hctx hty hval
    have hAl := hA.trans hA.symm
    have hctxA : InertCtx cdEqTheory U (.cdecl A :: Γ) := .cdecl hctx hAl
    have htyA : ∀ {i T}, LocalTyLookup (.cdecl A :: Γ) i T →
        (∃ w, Derives cdEqTheory U .safe (.cdecl A :: Γ) T (collapseCD T) (.sort w)) ∧
        RetractEndpoints U (.cdecl A :: Γ) T := by
      intro i T hlk; cases hlk with
      | zeroC => exact ⟨⟨u, by rw [collapseCD_lift]; exact hA1.weak cdEqTheory_closed _⟩, hA_ep.weak hctx _⟩
      | succ hlk' =>
        obtain ⟨⟨w, hw⟩, hep⟩ := hty hlk'
        exact ⟨⟨w, by rw [collapseCD_lift]; exact hw.weak cdEqTheory_closed _⟩, hep.weak hctx _⟩
    have hvalA : ∀ {i w T}, LocalValLookup (.cdecl A :: Γ) i w T →
        Derives cdEqTheory U .safe (.cdecl A :: Γ) w (collapseCD w) T ∧ RetractEndpoints U (.cdecl A :: Γ) w := by
      intro i w T hv; cases hv with
      | succ hv' =>
        obtain ⟨h1, hep⟩ := hval hv'
        exact ⟨by rw [collapseCD_lift]; exact h1.weak cdEqTheory_closed _, hep.weak hctx _⟩
    obtain ⟨hB1, hB2, hB_ep, hB'_ep, _, _⟩ := ihB hctxA htyA hvalA
    have hwf := ((Derives.forallEDF hA hB).forget (fun _ => cdEqTheory_closed)).levelScope
      (cdEqCtx_levelScope hctx)
    exact ⟨Derives.forallEDF hA1 hB1,
      Derives.forallEDF hA2 ((TypePath.one hA).change_cdecl cdEqTheory_closed hB2),
      ⟨⟨u, hA1⟩, hA_ep, ⟨v, hB1⟩, hB_ep⟩,
      ⟨⟨u, hA2⟩, hA'_ep, ⟨v, (TypePath.one hA).change_cdecl cdEqTheory_closed hB2⟩,
        hB'_ep.change_cdecl hctx hA⟩,
      ⟨_, .sortDF hwf.2.2 hwf.2.2 rfl⟩, trivial⟩
  | defeqDF hAB _ ihAB ih =>
    intro hctx hty hval
    obtain ⟨_, hB_r, _, hB_ep, _, _⟩ := ihAB hctx hty hval
    obtain ⟨h1, h2, e1, e2, _, _⟩ := ih hctx hty hval
    exact ⟨Derives.defeqDF hAB h1, Derives.defeqDF hAB h2, e1, e2, ⟨_, hB_r⟩, hB_ep⟩
  | @beta Γ A b a B hb ha ihb iha =>
    intro hctx hty hval
    obtain ⟨ha1, _, ha_ep, _, ⟨uA, hA_r⟩, hA_ep⟩ := iha hctx hty hval
    have hAl := hA_r.trans hA_r.symm
    have hctxA : InertCtx cdEqTheory U (.cdecl A :: Γ) := .cdecl hctx hAl
    have htyA : ∀ {i T}, LocalTyLookup (.cdecl A :: Γ) i T →
        (∃ w, Derives cdEqTheory U .safe (.cdecl A :: Γ) T (collapseCD T) (.sort w)) ∧
        RetractEndpoints U (.cdecl A :: Γ) T := by
      intro i T hlk; cases hlk with
      | zeroC => exact ⟨⟨uA, by rw [collapseCD_lift]; exact hA_r.weak cdEqTheory_closed _⟩, hA_ep.weak hctx _⟩
      | succ hlk' =>
        obtain ⟨⟨w, hw⟩, hep⟩ := hty hlk'
        exact ⟨⟨w, by rw [collapseCD_lift]; exact hw.weak cdEqTheory_closed _⟩, hep.weak hctx _⟩
    have hvalA : ∀ {i v T}, LocalValLookup (.cdecl A :: Γ) i v T →
        Derives cdEqTheory U .safe (.cdecl A :: Γ) v (collapseCD v) T ∧ RetractEndpoints U (.cdecl A :: Γ) v := by
      intro i v T hv; cases hv with
      | succ hv' =>
        obtain ⟨h1, hep⟩ := hval hv'
        exact ⟨by rw [collapseCD_lift]; exact h1.weak cdEqTheory_closed _, hep.weak hctx _⟩
    obtain ⟨hb1, _, hb_ep, _, ⟨vB, hB_r⟩, hB_ep⟩ := ihb hctxA htyA hvalA
    have h1 := Derives.appDF (Derives.lamDF hA_r hb1) ha1
    have h2 : Derives cdEqTheory U .safe Γ (b.inst a) (collapseCD (b.inst a)) (B.inst a) := by
      rw [collapseCD_inst]
      have hb_inst := hb1.inst_cdecl cdEqTheory_closed ha
      have ha_congr := InertDerives.inst_congr hAl ha1 (hb1.symm.trans hb1) (hB_r.trans hB_r.symm)
      exact hb_inst.trans ha_congr
    have hBa_r : Derives cdEqTheory U .safe Γ (B.inst a) (collapseCD (B.inst a)) (.sort vB) := by
      rw [collapseCD_inst]
      exact (hB_r.inst_cdecl cdEqTheory_closed ha).trans
        (InertDerives.inst_congr_type hAl ha1 (hB_r.symm.trans hB_r))
    exact ⟨h1, h2, trivial, RetractEndpoints.inst_cdecl hctx hAl ha1 ha_ep hb_ep,
      ⟨vB, hBa_r⟩, RetractEndpoints.inst_cdecl hctx hAl ha1 ha_ep hB_ep⟩
  | @eta Γ A B f hf ihf =>
    intro hctx hty hval
    obtain ⟨hf1, _, hf_ep, _, ⟨wPi, hPi_r⟩, hPi_ep⟩ := ihf hctx hty hval
    have ⟨⟨uA, hA_r⟩, _, _, _⟩ := hPi_ep
    have hbody_r : Derives cdEqTheory U .safe (.cdecl A :: Γ)
        (.app f.lift (.bvar 0)) (.app (collapseCD f).lift (.bvar 0)) B := by
      have hfw : Derives cdEqTheory U .safe (.cdecl A :: Γ) f.lift (collapseCD f).lift
          (.forallE A.lift (B.liftN 1 1)) := by
        simpa [Expr.lift, Expr.liftN] using hf1.weak cdEqTheory_closed (.cdecl A)
      have happ := Derives.appDF hfw (.bvar .zeroC)
      simpa [cdEq_lift1_inst0] using happ
    exact ⟨by simpa [collapseCD, collapseCD_lift] using Derives.lamDF hA_r hbody_r, hf1,
      trivial, hf_ep, ⟨wPi, hPi_r⟩, hPi_ep⟩
  | proofIrrel hp h1 h2 ihp ih1 ih2 =>
    intro hctx hty hval
    obtain ⟨hP_r, _, hP_ep, _, _, _⟩ := ihp hctx hty hval
    obtain ⟨hp1, _, ep1, _, _, _⟩ := ih1 hctx hty hval
    obtain ⟨hq1, _, eq1, _, _, _⟩ := ih2 hctx hty hval
    exact ⟨hp1, hq1, ep1, eq1, ⟨_, hP_r⟩, hP_ep⟩
  | delta hit _ hval => rcases cdEnv_visible_lookup hit with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hval
  | @extra Γ df ls law _ _ _ _ _ len =>
    intro _ _ _
    rcases cdEqTheory_equations_iff.1 law with rfl | rfl
    · cases ls with
      | cons _ _ => cases len
      | nil =>
        have hpiL : Derives cdEqTheory U .safe Γ (.forallE (.sort .zero) (.const constC []))
            (.forallE (.sort .zero) (.const constC [])) (.sort (.succ .zero)) :=
          cdEqTheory_pi_step.trans cdEqTheory_pi_step.symm
        have hSortT : Derives cdEqTheory U .safe Γ (.sort (.succ .zero)) (.sort (.succ .zero))
            (.sort (.succ (.succ .zero))) := .sortDF trivial trivial rfl
        refine ⟨by simpa [piEq, Expr.instL, VLevel.inst, collapseCD, constC, constD] using hpiL,
          by simpa [piEq, Expr.instL, VLevel.inst, collapseCD, constC, constD] using (cdEqTheory_pi_step (U := U) (Γ := Γ)).symm,
          ?_, ?_,
          ⟨_, by simpa [piEq, Expr.instL, VLevel.inst, collapseCD] using hSortT⟩,
          by simp [piEq, Expr.instL, VLevel.inst, RetractEndpoints]⟩
        · simp only [piEq, Expr.instL, VLevel.inst, RetractEndpoints]
          exact ⟨⟨_, .sortDF trivial trivial rfl⟩, trivial,
            ⟨_, by simpa [collapseCD, constC, constD] using (cdEqTheory_constC (U := U) (Γ := .cdecl (.sort .zero) :: Γ))⟩,
            trivial⟩
        · simp only [piEq, Expr.instL, VLevel.inst, RetractEndpoints]
          exact ⟨⟨_, .sortDF trivial trivial rfl⟩, trivial,
            ⟨_, by simpa [collapseCD, constC, constD] using (cdEqTheory_cd_step (U := U) (Γ := .cdecl (.sort .zero) :: Γ)).symm⟩,
            trivial⟩
    · cases ls with
      | cons _ _ => cases len
      | nil =>
        have hSortT : Derives cdEqTheory U .safe Γ (.sort (.succ .zero)) (.sort (.succ .zero))
            (.sort (.succ (.succ .zero))) := .sortDF trivial trivial rfl
        exact ⟨by simpa [cdEq, Expr.instL, VLevel.inst, collapseCD, constC, constD] using (cdEqTheory_constC (U := U) (Γ := Γ)),
          by simpa [cdEq, Expr.instL, VLevel.inst, collapseCD, constC, constD] using (cdEqTheory_cd_step (U := U) (Γ := Γ)).symm,
          by simp [cdEq, Expr.instL, RetractEndpoints],
          by simp [cdEq, Expr.instL, RetractEndpoints],
          ⟨_, by simpa [cdEq, Expr.instL, VLevel.inst, collapseCD] using hSortT⟩,
          by simp [cdEq, Expr.instL, VLevel.inst, RetractEndpoints]⟩
  | @letDF Γ A A' u v v' b b' B hA hv hb ihA ihv ihb =>
    intro hctx hty hval
    obtain ⟨hA1, hA2, hA_ep, _, _, _⟩ := ihA hctx hty hval
    obtain ⟨hv1, hv2, hv_ep, _, _, _⟩ := ihv hctx hty hval
    have hAl := hA.trans hA.symm; have hvl := hv.trans hv.symm
    have hctxL : InertCtx cdEqTheory U (.ldecl A v :: Γ) := .ldecl hctx hAl hvl
    have htyL : ∀ {i T}, LocalTyLookup (.ldecl A v :: Γ) i T →
        (∃ w, Derives cdEqTheory U .safe (.ldecl A v :: Γ) T (collapseCD T) (.sort w)) ∧
        RetractEndpoints U (.ldecl A v :: Γ) T := by
      intro i T hlk; cases hlk with
      | zeroL => exact ⟨⟨u, by rw [collapseCD_lift]; exact hA1.weak cdEqTheory_closed _⟩, hA_ep.weak hctx _⟩
      | succ hlk' =>
        obtain ⟨⟨w, hw⟩, hep⟩ := hty hlk'
        exact ⟨⟨w, by rw [collapseCD_lift]; exact hw.weak cdEqTheory_closed _⟩, hep.weak hctx _⟩
    have hvalL : ∀ {i w T}, LocalValLookup (.ldecl A v :: Γ) i w T →
        Derives cdEqTheory U .safe (.ldecl A v :: Γ) w (collapseCD w) T ∧ RetractEndpoints U (.ldecl A v :: Γ) w := by
      intro i w T hlk; cases hlk with
      | zero => exact ⟨by rw [collapseCD_lift]; exact hv1.weak cdEqTheory_closed _, hv_ep.weak hctx _⟩
      | succ hlk' =>
        obtain ⟨h1, hep⟩ := hval hlk'
        exact ⟨by rw [collapseCD_lift]; exact h1.weak cdEqTheory_closed _, hep.weak hctx _⟩
    obtain ⟨hb1, hb2, _, _, ⟨wB, hB_r⟩, hB_ep⟩ := ihb hctxL htyL hvalL
    have h1 := Derives.letDF hA1 hv1 hb1
    have hlet2 := Derives.letDF hA2 (Derives.defeqDF hA hv2) (cdEq_change_ldecl hA hv hb2)
    have hB_v_v' : Derives cdEqTheory U .safe Γ (B.inst v) (B.inst v') (.sort wB) :=
      cdEq_inst_congr_type_ldecl hAl hv (hB_r.trans hB_r.symm)
    have hBv_r : Derives cdEqTheory U .safe Γ (B.inst v) (collapseCD (B.inst v)) (.sort wB) := by
      rw [collapseCD_inst]
      exact (hB_r.inst_ldecl cdEqTheory_closed hvl).trans
        (cdEq_inst_congr_type_ldecl hAl hv1 (hB_r.symm.trans hB_r))
    exact ⟨h1, Derives.defeqDF hB_v_v'.symm hlet2,
      trivial, trivial, ⟨wB, hBv_r⟩, RetractEndpoints.inst_ldecl hctx hAl hv1 hv_ep hB_ep⟩
  | @zeta Γ A v b B hv hb ihv ihb =>
    intro hctx hty hval
    obtain ⟨hv1, _, hv_ep, _, ⟨uA, hA_r⟩, hA_ep⟩ := ihv hctx hty hval
    have hAl := hA_r.trans hA_r.symm
    have hctxL : InertCtx cdEqTheory U (.ldecl A v :: Γ) := .ldecl hctx hAl hv
    have htyL : ∀ {i T}, LocalTyLookup (.ldecl A v :: Γ) i T →
        (∃ w, Derives cdEqTheory U .safe (.ldecl A v :: Γ) T (collapseCD T) (.sort w)) ∧
        RetractEndpoints U (.ldecl A v :: Γ) T := by
      intro i T hlk; cases hlk with
      | zeroL => exact ⟨⟨uA, by rw [collapseCD_lift]; exact hA_r.weak cdEqTheory_closed _⟩, hA_ep.weak hctx _⟩
      | succ hlk' =>
        obtain ⟨⟨w, hw⟩, hep⟩ := hty hlk'
        exact ⟨⟨w, by rw [collapseCD_lift]; exact hw.weak cdEqTheory_closed _⟩, hep.weak hctx _⟩
    have hvalL : ∀ {i w T}, LocalValLookup (.ldecl A v :: Γ) i w T →
        Derives cdEqTheory U .safe (.ldecl A v :: Γ) w (collapseCD w) T ∧ RetractEndpoints U (.ldecl A v :: Γ) w := by
      intro i w T hlk; cases hlk with
      | zero => exact ⟨by rw [collapseCD_lift]; exact hv1.weak cdEqTheory_closed _, hv_ep.weak hctx _⟩
      | succ hlk' =>
        obtain ⟨h1, hep⟩ := hval hlk'
        exact ⟨by rw [collapseCD_lift]; exact h1.weak cdEqTheory_closed _, hep.weak hctx _⟩
    obtain ⟨hb1, _, hb_ep, _, ⟨wB, hB_r⟩, hB_ep⟩ := ihb hctxL htyL hvalL
    have h1 := Derives.letDF hA_r hv1 hb1
    have h2 : Derives cdEqTheory U .safe Γ (b.inst v) (collapseCD (b.inst v)) (B.inst v) := by
      rw [collapseCD_inst]
      have hz1 := Derives.zeta hv hb
      have hlet := Derives.letDF hAl hv1 hb1
      have hz2 := Derives.zeta (hv1.symm.trans hv1) (cdEq_change_ldecl_val hv1 (hb1.symm.trans hb1))
      have hB_vv := cdEq_inst_congr_type_ldecl hAl hv1 (hB_r.trans hB_r.symm)
      exact hz1.symm.trans (hlet.trans (Derives.defeqDF hB_vv.symm hz2))
    have hBv_r : Derives cdEqTheory U .safe Γ (B.inst v) (collapseCD (B.inst v)) (.sort wB) := by
      rw [collapseCD_inst]
      exact (hB_r.inst_ldecl cdEqTheory_closed hv).trans
        (cdEq_inst_congr_type_ldecl hAl hv1 (hB_r.symm.trans hB_r))
    exact ⟨h1, h2, trivial, RetractEndpoints.inst_ldecl hctx hAl hv1 hv_ep hb_ep,
      ⟨wB, hBv_r⟩, RetractEndpoints.inst_ldecl hctx hAl hv1 hv_ep hB_ep⟩
  | natLitDF hit =>
    rcases cdEnv_visible_lookup hit with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 natName_ne_constC
    · exact absurd h1 natName_ne_constD
  | strLitDF rev => cases rev
  | projDF grant => exact absurd grant cdEqTheory_no_proj
  | projBeta grant => exact absurd grant cdEqTheory_no_proj
  | structEta grant => exact absurd grant cdEqTheory_no_eta
  | unique _ _ _ _ ihx ihy _ =>
    intro hctx hty hval
    obtain ⟨hx1, _, ex1, _, hTr, hTep⟩ := ihx hctx hty hval
    obtain ⟨hy1, _, ey1, _, _, _⟩ := ihy hctx hty hval
    exact ⟨hx1, hy1, ex1, ey1, hTr, hTep⟩

private theorem cdEqCtx_vals_and_subst {U : Nat} {Γ : List LocalDecl}
    (hctx : InertCtx cdEqTheory U Γ) :
    (∀ {i A}, LocalTyLookup Γ i A →
      (∃ u, Derives cdEqTheory U .safe Γ A (collapseCD A) (.sort u)) ∧ RetractEndpoints U Γ A) ∧
    (∀ {i v A}, LocalValLookup Γ i v A →
      Derives cdEqTheory U .safe Γ v (collapseCD v) A ∧ RetractEndpoints U Γ v) ∧
    InertSubstSelf cdEqTheory U Γ Subst.id (mapCtx collapseCD Γ) := by
  induction hctx with
  | nil =>
    refine ⟨?_, ?_, InertSubstSelf.mk ?_ ?_⟩
    · intro _ _ h; cases h
    · intro _ _ _ h; cases h
    · intro _ _ h; cases h
    · intro _ _ _ h; cases h
  | @cdecl Γ A u hprev hA ih =>
    obtain ⟨hty, hval, hS⟩ := ih
    obtain ⟨hA_r, _, hA_ep, _, _, _⟩ := cdEq_retract_aux hA hprev hty hval
    refine ⟨fun {i T} hlk => ?_, fun {i v T} hlk => ?_, InertSubstSelf.mk ?_ ?_⟩
    · cases hlk with
      | zeroC => exact ⟨⟨u, by rw [collapseCD_lift]; exact hA_r.weak cdEqTheory_closed _⟩, hA_ep.weak hprev _⟩
      | succ hlk' =>
        obtain ⟨⟨w, hw⟩, hep⟩ := hty hlk'
        exact ⟨⟨w, by rw [collapseCD_lift]; exact hw.weak cdEqTheory_closed _⟩, hep.weak hprev _⟩
    · cases hlk with
      | succ hlk' =>
        obtain ⟨h1, hep⟩ := hval hlk'
        exact ⟨by rw [collapseCD_lift]; exact h1.weak cdEqTheory_closed _, hep.weak hprev _⟩
    · intro i B hlk; rw [esubst_id]
      cases hlk with
      | zeroC =>
        exact Derives.defeqDF (hA_r.weak cdEqTheory_closed (.cdecl A)) (.bvar .zeroC)
      | succ hlk' =>
        have h := hS.bvar hlk'; rw [esubst_id] at h
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          h.weak cdEqTheory_closed (.cdecl A)
    · intro i w B hlk; rw [esubst_id, esubst_id]
      cases hlk with
      | succ hlk' =>
        have h := hS.bvarZeta hlk'; rw [esubst_id, esubst_id] at h
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          h.weak cdEqTheory_closed (.cdecl A)
  | @ldecl Γ A v u hprev hA hv ih =>
    obtain ⟨hty, hval, hS⟩ := ih
    obtain ⟨hA_r, _, hA_ep, _, _, _⟩ := cdEq_retract_aux hA hprev hty hval
    obtain ⟨hv_r, _, hv_ep, _, _, _⟩ := cdEq_retract_aux hv hprev hty hval
    refine ⟨fun {i T} hlk => ?_, fun {i w T} hlk => ?_, InertSubstSelf.mk ?_ ?_⟩
    · cases hlk with
      | zeroL => exact ⟨⟨u, by rw [collapseCD_lift]; exact hA_r.weak cdEqTheory_closed _⟩, hA_ep.weak hprev _⟩
      | succ hlk' =>
        obtain ⟨⟨w, hw⟩, hep⟩ := hty hlk'
        exact ⟨⟨w, by rw [collapseCD_lift]; exact hw.weak cdEqTheory_closed _⟩, hep.weak hprev _⟩
    · cases hlk with
      | zero => exact ⟨by rw [collapseCD_lift]; exact hv_r.weak cdEqTheory_closed _, hv_ep.weak hprev _⟩
      | succ hlk' =>
        obtain ⟨h1, hep⟩ := hval hlk'
        exact ⟨by rw [collapseCD_lift]; exact h1.weak cdEqTheory_closed _, hep.weak hprev _⟩
    · intro i B hlk; rw [esubst_id]
      cases hlk with
      | zeroL =>
        exact Derives.defeqDF (hA_r.weak cdEqTheory_closed (.ldecl A v)) (.bvar .zeroL)
      | succ hlk' =>
        have h := hS.bvar hlk'; rw [esubst_id] at h
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          h.weak cdEqTheory_closed (.ldecl A v)
    · intro i w B hlk; rw [esubst_id, esubst_id]
      cases hlk with
      | zero =>
        exact Derives.defeqDF (hA_r.weak cdEqTheory_closed (.ldecl A v))
          ((Derives.bvarZeta .zero).trans (hv_r.weak cdEqTheory_closed (.ldecl A v)))
      | succ hlk' =>
        have h := hS.bvarZeta hlk'; rw [esubst_id, esubst_id] at h
        simpa [Subst.id, Expr.lift, Expr.liftN, Expr.liftN_bvar] using
          h.weak cdEqTheory_closed (.ldecl A v)

/-- `collapseCD` is a conservative retraction from `cdEqTheory` onto `oneConstTheory`. -/
public theorem cdEq_retraction (U : Nat) :
    ConservativeRetraction cdEqTheory oneConstTheory U collapseCD where
  closed := cdEqTheory_closed
  products := cdEqTheory_products
  forward := collapseCD_forward U
  backward hctx d := by
    have dw := d.weakenTheory oneConstTheory_grows_cdEqTheory
    simpa [esubst_id] using cdEq_subst_self dw (cdEqCtx_vals_and_subst hctx).2.2
  retract_formed hctx hA :=
    let h := cdEqCtx_vals_and_subst hctx
    TypePath.one (cdEq_retract_aux hA hctx h.1 h.2.1).1

/-- Full sort inversion for `cdEqTheory` (transferred via `cdEq_retraction`). -/
public theorem cdEqTheory_sort_inv {U : Nat} {Γ : List LocalDecl} {l m : VLevel}
    (hctx : InertCtx cdEqTheory U Γ) (p : TypePath cdEqTheory U .safe Γ (.sort l) (.sort m)) :
    l ≈ m :=
  (cdEq_retraction U).transfer_sorts (fun h p => inert_sort_inv oneConstTheory_inert h p) hctx p

/-- Full product inversion for `cdEqTheory` (transferred via `cdEq_retraction`). -/
public theorem cdEqTheory_forallE_inv {U : Nat} {Γ : List LocalDecl} {A B C D : Expr}
    (hctx : InertCtx cdEqTheory U Γ)
    (p : TypePath cdEqTheory U .safe Γ (.forallE A B) (.forallE C D)) :
    TypePath cdEqTheory U .safe Γ A C ∧ TypePath cdEqTheory U .safe (.cdecl A :: Γ) B D :=
  (cdEq_retraction U).transfer_forallE (fun h p => inert_forallE_inv oneConstTheory_inert h p) hctx p

/-- Disjointness of sorts and products for `cdEqTheory`. -/
public theorem cdEqTheory_sort_forallE_false {U : Nat} {Γ : List LocalDecl} {l : VLevel}
    {A B : Expr} (hctx : InertCtx cdEqTheory U Γ) :
    ¬ TypePath cdEqTheory U .safe Γ (.sort l) (.forallE A B) :=
  (cdEq_retraction U).transfer_sort_forallE_false
    (fun h => inert_sort_forallE_false oneConstTheory_inert h) hctx

/-- `piEqTheory` inherits sort inversion along the inclusion `Grows piEqTheory cdEqTheory`. -/
public theorem piEqTheory_sort_inv {U : Nat} {Γ : List LocalDecl} {l m : VLevel}
    (hctx : InertCtx piEqTheory U Γ) (p : TypePath piEqTheory U .safe Γ (.sort l) (.sort m)) :
    l ≈ m :=
  (SortMorphism.ofGrows U piEqTheory_grows_cdEqTheory).transfer_sorts cdEqTheory_sort_inv hctx p

/-- `piEqTheory` inherits `Sort ≠ forallE` disjointness along `Grows piEqTheory cdEqTheory`. -/
public theorem piEqTheory_sort_forallE_false {U : Nat} {Γ : List LocalDecl} {l : VLevel}
    {A B : Expr} (hctx : InertCtx piEqTheory U Γ) :
    ¬ TypePath piEqTheory U .safe Γ (.sort l) (.forallE A B) :=
  (SortMorphism.ofGrows U piEqTheory_grows_cdEqTheory).transfer_sort_forallE_false
    cdEqTheory_sort_forallE_false hctx

/-! ## 4. Finite-shape model `PiEqLE` proving `piEqTheory` fails product inversion -/

/-- Empty-inhabitant non-bottom type shape `∀ ⊥, ⊥`: strictly above `⊥`, typed at `Type`,
and inhabited only by `≤ ⊥`. -/
def S0W : WShape 1 := WShape.forallE (n := 0) WShape.bot WShapeFun.bot
def S0 : TShape := S0W.T

theorem S0_not_le_bot : ¬ S0 ≤ TShape.bot := fun h => by
  have := TShape.le_bot.1 h; cases this

theorem S0_hasType_type : S0.HasType TShape.type := by
  rw [TShape.HasType.def (Nat.le_refl 1) (Nat.zero_le 1)]
  dsimp only [S0, S0W, WShape.T, TShape.type, TShape.sort]
  rw [WShape.lift_self, WShape.lift_sort]
  refine Shape.HasType.forallE_sort_iff.2
    ⟨WShape.HasDom.bot (WShape.HasType.bot_iff.2 Shape.HasType.sort_type), ?_⟩
  intro x y hmem
  rcases List.mem_singleton.mp hmem with h
  cases h
  exact Shape.HasType.bot_iff.2 Shape.HasType.sort_type

private theorem WShapeFun_lift_bot {n m : Nat} (le : n ≤ m) :
    (WShapeFun.bot (n := n)).lift m le = WShapeFun.bot := by
  apply Subtype.ext
  change ShapeFun.lift (Shape.lift m) ShapeFun.bot = ShapeFun.bot
  simp [ShapeFun.lift, ShapeFun.bot, Shape.lift_bot]

theorem S0_inhabitant_bot {m : TShape} (ht : m.HasType S0) : m ≤ TShape.bot := by
  rcases TShape.HasType.forallE_inv ht with hbot | ⟨n_g, g, hnz, rfl, hlam⟩
  · exact hbot
  · rcases hnz with ⟨⟨ox, oy⟩, hom, hoy⟩
    let oxw : WShape n_g := ⟨ox, (g.2.2 (ox, oy) hom).1⟩
    let oyw : WShape n_g := ⟨oy, (g.2.2 (ox, oy) hom).2⟩
    let K := max n_g 0
    have hng : n_g ≤ K := Nat.le_max_left n_g 0
    have happ_ty := WShape.HasType.app_lam hlam (oxw.lift K hng)
    rw [WShapeFun_lift_bot, WShapeFun.bot_app] at happ_ty
    have happ_bot : ((g.lift K hng).app (oxw.lift K hng)).T ≤ TShape.bot :=
      TShape.HasType.bot_r (TShape.HasType.T_iff.2 happ_ty) (TShape.le_bot.2 rfl)
    have hm_lift : ((oxw.lift K hng).1, (oyw.lift K hng).1) ∈ (g.lift K hng).1 :=
      List.mem_map.2 ⟨(ox, oy), hom, rfl⟩
    have hoy_le : (oyw.lift K hng).T ≤ ((g.lift K hng).app (oxw.lift K hng)).T :=
      WShape.le_to_T (WShapeFun.app_of_mem (x := oxw.lift K hng) (y := oyw.lift K hng) hm_lift)
    have hoy_bot : oyw.T ≤ TShape.bot :=
      TShape.le_trans (TShape.lift_eqv hng).1 (TShape.le_trans hoy_le happ_bot)
    exact absurd (Shape.le_bot.2 (congrArg Subtype.val (TShape.le_bot.1 hoy_bot))) hoy

/-- Decidable check for `x ≤ S0`. -/
def isLeS0 (x : TShape) : Bool :=
  let k := max x.1 1
  Shape.le (x.2.lift k (Nat.le_max_left _ _)).1 (S0W.lift k (Nat.le_max_right _ _)).1

theorem isLeS0_iff (x : TShape) : isLeS0 x = true ↔ x ≤ S0 :=
  (TShape.LE.def (x := x) (y := S0) (Nat.le_max_left x.1 1) (Nat.le_max_right x.1 1)).symm

/-- Top-level erasure collapsing everything `≤ S0` to `⊥` while keeping all other shapes. -/
def eraseS0 (x : TShape) : TShape :=
  if isLeS0 x then TShape.bot else x

theorem eraseS0_le (x : TShape) : eraseS0 x ≤ x := by
  unfold eraseS0; split
  · exact TShape.bot_le _
  · exact TShape.le_refl _

theorem eraseS0_mono {x y : TShape} (h : x ≤ y) : eraseS0 x ≤ eraseS0 y := by
  unfold eraseS0
  cases hy : isLeS0 y
  · simp only [Bool.false_eq_true, ↓reduceIte]; split
    · exact TShape.bot_le _
    · exact h
  · have hx : isLeS0 x = true := (isLeS0_iff x).2 (TShape.le_trans h ((isLeS0_iff y).1 hy))
    simp [hx, TShape.le_refl]

theorem eraseS0_hasType {m a : TShape} (ht : m.HasType a) : m.HasType (eraseS0 a) := by
  unfold eraseS0
  cases ha : isLeS0 a
  · simp [ht]
  · simp only [↓reduceIte]
    have hm_bot : m ≤ TShape.bot :=
      S0_inhabitant_bot (TShape.HasType.mono_r ((isLeS0_iff a).1 ha) S0_hasType_type ht)
    exact TShape.HasType.mono_equiv (TShape.bot_le m) hm_bot
      (TShape.HasType.bot_iff.2 (TShape.HasType.bot_iff.2 TShape.HasType.sort_type))

theorem eraseS0_hasType_sort {a : TShape} {r : Bool} (ht : a.HasType (TShape.sort r)) :
    (eraseS0 a).HasType (TShape.sort r) := by
  unfold eraseS0; split
  · exact TShape.HasType.bot_iff.2 TShape.HasType.sort_type
  · exact ht

theorem eraseS0_of_le_S0 {x : TShape} (h : x ≤ S0) : eraseS0 x ≤ TShape.bot := by
  unfold eraseS0; simp [(isLeS0_iff x).2 h, TShape.le_refl]

/-- Finite-shape model for `piEqTheory`: `c ↦ S0`, `d ↦ ⊥`, and `forallE` codomains
pass through `eraseS0`, equating `∀ _ : Prop, c` with `∀ _ : Prop, d` while
separating `c` from `d`. -/
inductive PiEqLE : Valuation → TShape → Expr → Prop where
  | bot {ρ : Valuation} {m : TShape} {e : Expr} :
      m ≤ TShape.bot → PiEqLE ρ m e
  | bvar {ρ : Valuation} {m : TShape} {i : Nat} :
      m ≤ ρ i → PiEqLE ρ m (.bvar i)
  | sort {ρ : Valuation} {m : TShape} {l : VLevel} :
      m ≤ TShape.sort (vlevelNonZero l) → PiEqLE ρ m (.sort l)
  | constC {ρ : Valuation} {m : TShape} :
      m ≤ S0 → PiEqLE ρ m (.const constC [])
  | app {ρ : Valuation} {f a m : TShape} {F X : Expr} :
      PiEqLE ρ f F → PiEqLE ρ a X → m ≤ TShape.app f a → PiEqLE ρ m (.app F X)
  | lam {ρ : Valuation} {n : Nat} {a : WShape n} {f : WShapeFun n} {m : TShape} {A F : Expr} :
      PiEqLE ρ a.T A →
      WShape.HasDom f a →
      (∀ x : WShape n, x.HasType a → PiEqLE (ρ.push x.T) (f.app x).T F) →
      m ≤ (WShape.lam' f).T →
      PiEqLE ρ m (.lam A F)
  | forallE {ρ : Valuation} {n : Nat} {b b' : WShape n} {f : WShapeFun n} {m : TShape}
      {B F : Expr} (c : WShape n → TShape) :
      PiEqLE ρ b.T B →
      PiEqLE ρ b'.T B →
      WShape.HasDom f b' →
      (∀ x : WShape n, x.HasType b' → PiEqLE (ρ.push x.T) (c x) F) →
      (∀ x : WShape n, x.HasType b' → (f.app x).T ≤ eraseS0 (c x)) →
      m ≤ (WShape.forallE b f).T →
      PiEqLE ρ m (.forallE B F)

namespace PiEqLE

theorem mono {ρ : Valuation} {m₁ m₂ : TShape} {e : Expr}
    (hle : m₁ ≤ m₂) (h : PiEqLE ρ m₂ e) : PiEqLE ρ m₁ e := by
  cases h with
  | bot hb => exact .bot (TShape.le_trans hle hb)
  | bvar hb => exact .bvar (TShape.le_trans hle hb)
  | sort hb => exact .sort (TShape.le_trans hle hb)
  | constC hb => exact .constC (TShape.le_trans hle hb)
  | app hf ha hb => exact .app hf ha (TShape.le_trans hle hb)
  | lam ha hd hb hle' => exact .lam ha hd hb (TShape.le_trans hle hle')
  | forallE c hb hb' hd hc hfc hle' => exact .forallE c hb hb' hd hc hfc (TShape.le_trans hle hle')

theorem mono_l {ρ₁ ρ₂ : Valuation} {m : TShape} {e : Expr}
    (hρ : ρ₁.LE ρ₂) (h : PiEqLE ρ₁ m e) : PiEqLE ρ₂ m e := by
  induction h generalizing ρ₂ with
  | bot hb => exact .bot hb
  | bvar hb => exact .bvar (TShape.le_trans hb (hρ _))
  | sort hb => exact .sort hb
  | constC hb => exact .constC hb
  | app _ _ hb ihf iha => exact .app (ihf hρ) (iha hρ) hb
  | lam _ hd _ hle iha ihb =>
    exact .lam (iha hρ) hd (fun x hx => ihb x hx (hρ.push (TShape.le_refl _))) hle
  | forallE c _ _ hd _ hfc hle ihb ihb' ihbody =>
    exact .forallE c (ihb hρ) (ihb' hρ) hd
      (fun x hx => ihbody x hx (hρ.push (TShape.le_refl _))) hfc hle

theorem bvar_iff {ρ : Valuation} {m : TShape} {i : Nat} :
    PiEqLE ρ m (.bvar i) ↔ m ≤ ρ i :=
  ⟨fun h => by cases h with | bot hb => exact TShape.le_trans hb (TShape.bot_le _) | bvar hb => exact hb,
   .bvar⟩

theorem sort_le {ρ : Valuation} {m : TShape} {l : VLevel} (h : PiEqLE ρ m (.sort l)) :
    m ≤ TShape.sort (vlevelNonZero l) := by
  cases h with
  | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
  | sort hb => exact hb

theorem constC_le {ρ : Valuation} {m : TShape} (h : PiEqLE ρ m (.const InversionTransfer.constC [])) :
    m ≤ S0 := by
  cases h with
  | bot hb => exact TShape.le_trans hb (TShape.bot_le _)
  | constC hb => exact hb

theorem constD_le {ρ : Valuation} {m : TShape} (h : PiEqLE ρ m (.const constD [])) :
    m ≤ TShape.bot := by
  generalize he : Expr.const constD [] = e at h
  cases h with
  | bot hb => exact hb
  | constC => exact absurd (Expr.const.inj he).1 constD_ne_constC
  | _ => cases he

theorem liftN_iff {ρ₁ ρ₂ : Valuation} {n k : Nat} {m : TShape} {e : Expr}
    (h1 : ∀ i, i < k → ρ₁ i = ρ₂ i)
    (h2 : ∀ i, k ≤ i → ρ₁ i = ρ₂ (n + i)) :
    PiEqLE ρ₁ m e ↔ PiEqLE ρ₂ m (e.liftN n k) := by
  constructor
  · intro h
    induction h generalizing k ρ₂ with
    | bot hb => exact .bot hb
    | @bvar ρ m i hb =>
      simp only [Expr.liftN, Lean4Lean.liftVar]
      split
      · next hlt => exact .bvar (h1 i hlt ▸ hb)
      · next hge => exact .bvar (h2 i (Nat.le_of_not_lt hge) ▸ hb)
    | sort hb => exact .sort hb
    | constC hb => exact .constC hb
    | app _ _ hb ihf iha => exact .app (ihf h1 h2) (iha h1 h2) hb
    | lam _ hd _ hle iha ihb =>
      refine .lam (iha h1 h2) hd (fun x hx => ihb x hx (fun i hi => ?_) (fun i hi => ?_)) hle
      · cases i with | zero => rfl | succ j => exact h1 j (Nat.lt_of_succ_lt_succ hi)
      · cases i with | zero => omega | succ j => simpa [Valuation.push, Nat.add_succ] using h2 j (Nat.le_of_succ_le_succ hi)
    | forallE c _ _ hd _ hfc hle ihb ihb' ihbody =>
      refine .forallE c (ihb h1 h2) (ihb' h1 h2) hd
        (fun x hx => ihbody x hx (fun i hi => ?_) (fun i hi => ?_)) hfc hle
      · cases i with | zero => rfl | succ j => exact h1 j (Nat.lt_of_succ_lt_succ hi)
      · cases i with | zero => omega | succ j => simpa [Valuation.push, Nat.add_succ] using h2 j (Nat.le_of_succ_le_succ hi)
  · intro h
    generalize heq : e.liftN n k = e' at h
    induction h generalizing e k ρ₁ with
    | bot hb => exact .bot hb
    | bvar hb =>
      cases e with
      | bvar j =>
        simp only [Expr.liftN, Lean4Lean.liftVar] at heq
        split at heq
        · next hlt => cases heq; exact .bvar (h1 _ hlt ▸ hb)
        · next hge => cases heq; exact .bvar (h2 _ (Nat.le_of_not_lt hge) ▸ hb)
      | _ => cases heq
    | sort hb => cases e with | sort _ => cases heq; exact .sort hb | _ => cases heq
    | constC hb => cases e with | const _ _ => cases heq; exact .constC hb | _ => cases heq
    | app _ _ hb ihf iha =>
      cases e with | app _ _ => cases heq; exact .app (ihf h1 h2 rfl) (iha h1 h2 rfl) hb | _ => cases heq
    | lam _ hd _ hle iha ihb =>
      cases e with
      | lam _ _ =>
        cases heq
        refine .lam (iha h1 h2 rfl) hd
          (fun x hx => ihb x hx (fun i hi => ?_) (fun i hi => ?_) rfl) hle
        · cases i with | zero => rfl | succ j => exact h1 j (Nat.lt_of_succ_lt_succ hi)
        · cases i with | zero => omega | succ j => simpa [Valuation.push, Nat.add_succ] using h2 j (Nat.le_of_succ_le_succ hi)
      | _ => cases heq
    | forallE c _ _ hd _ hfc hle ihb ihb' ihbody =>
      cases e with
      | forallE _ _ =>
        cases heq
        refine .forallE c (ihb h1 h2 rfl) (ihb' h1 h2 rfl) hd
          (fun x hx => ihbody x hx (fun i hi => ?_) (fun i hi => ?_) rfl) hfc hle
        · cases i with | zero => rfl | succ j => exact h1 j (Nat.lt_of_succ_lt_succ hi)
        · cases i with | zero => omega | succ j => simpa [Valuation.push, Nat.add_succ] using h2 j (Nat.le_of_succ_le_succ hi)
      | _ => cases heq

theorem weak_iff {ρ : Valuation} {x m : TShape} {e : Expr} :
    PiEqLE (ρ.push x) m e.lift ↔ PiEqLE ρ m e :=
  (liftN_iff (n := 1) (k := 0) (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun _ _ => by simp [Valuation.push, Nat.one_add])).symm

theorem weak {ρ : Valuation} {x m : TShape} {e : Expr} (h : PiEqLE ρ m e) :
    PiEqLE (ρ.push x) m e.lift := weak_iff.2 h

theorem subst_of {ρ ρ' : Valuation} {m : TShape} {M : Expr} {σ : Subst}
    (hM : PiEqLE ρ' m M) (hσ : ∀ i, PiEqLE ρ (ρ' i) (σ i)) :
    PiEqLE ρ m (esubst σ M) := by
  induction hM generalizing ρ σ with
  | bot hb => exact .bot hb
  | bvar hb => exact (hσ _).mono hb
  | sort hb => exact .sort hb
  | constC hb => exact .constC hb
  | app _ _ hb ihf iha => exact .app (ihf hσ) (iha hσ) hb
  | lam _ hd _ hle iha ihb =>
    refine .lam (iha hσ) hd (fun x hx => ihb x hx fun i => ?_) hle
    cases i with
    | zero => exact .bvar (TShape.le_refl _)
    | succ j => exact (hσ j).weak
  | forallE c _ _ hd _ hfc hle ihb ihb' ihbody =>
    refine .forallE c (ihb hσ) (ihb' hσ) hd (fun x hx => ihbody x hx fun i => ?_) hfc hle
    cases i with
    | zero => exact .bvar (TShape.le_refl _)
    | succ j => exact (hσ j).weak

theorem inst_of {ρ : Valuation} {a m : TShape} {F A : Expr}
    (hF : PiEqLE (ρ.push a) m F) (hA : PiEqLE ρ a A) : PiEqLE ρ m (F.inst A) := by
  rw [inst_eq_esubst, Subst.liftAt_zero]
  refine subst_of hF fun i => ?_
  cases i with
  | zero => exact hA
  | succ j => exact .bvar (TShape.le_refl _)

theorem lam_inv' {ρ : Valuation} {n : Nat} {f : WShapeFun n} {A F : Expr}
    (h : PiEqLE ρ (WShape.lam' f).T (.lam A F)) (x : WShape n) :
    PiEqLE (ρ.push x.T) (f.app x).T F := by
  by_cases hnz : ShapeFun.NonZero f.1
  · cases h with
    | bot hb =>
      have hne : (WShape.lam' f).1 ≠ Shape.bot := by
        unfold WShape.lam'; simp [hnz]; exact fun h => nomatch h
      exact absurd (congrArg Subtype.val (TShape.le_bot.1 hb)) hne
    | @lam _ m a₀ g _ _ _ _ hd hbody hle =>
      have hlam : WShape.lam' f = WShape.lam f hnz := by unfold WShape.lam'; simp [hnz]
      rw [hlam] at hle
      obtain ⟨p, hp_le, hp_ty, hgx⟩ := WShape.HasDom.elim_T hd x.T
      have hfx_le : (f.app x).T ≤ (g.app p).T := by
        have h1 := TShape.app_lam_eqv f hnz x
        have h2 := TShape.app_mono hle (TShape.le_refl x.T)
        exact TShape.le_trans h1.2 (TShape.le_trans h2 hgx)
      exact ((hbody p hp_ty).mono hfx_le).mono_l ((Valuation.LE.refl ρ).push hp_le)
  · rw [WShapeFun.app_of_not_nonZero hnz x]
    exact .bot (TShape.le_bot.2 rfl)

theorem lam_inv {ρ : Valuation} {n : Nat} {f : WShapeFun n} {A F X : Expr} {x : WShape n}
    (h : PiEqLE ρ (WShape.lam' f).T (.lam A F)) (hx : PiEqLE ρ x.T X) :
    PiEqLE ρ (f.app x).T (F.inst X) :=
  inst_of (lam_inv' h x) hx

theorem forallE_inv' {ρ : Valuation} {n : Nat} {b : WShape n} {f : WShapeFun n} {B F : Expr}
    (h : PiEqLE ρ (WShape.forallE b f).T (.forallE B F)) :
    PiEqLE ρ b.T B ∧ ∀ x : WShape n, PiEqLE (ρ.push x.T) (f.app x).T F := by
  cases h with
  | bot hb => have := TShape.le_bot.1 hb; cases this
  | @forallE _ m b₀ b₀' g _ _ _ c hb₀ _ hd hc hfc hle =>
    rcases TShape.le_forallE_inv hle with hbot | ⟨n', b', f', heq, hb_le, hf_le⟩
    · have := TShape.le_bot.1 hbot; cases this
    · have hnn : n = n' := Nat.succ.inj (congrArg Sigma.fst heq)
      subst hnn
      have hpair := eq_of_heq (Sigma.mk.inj heq).2
      have hval := ShapeS.forallE.inj (congrArg Subtype.val hpair)
      have hb_eq : b = b' := Subtype.ext hval.1
      have hf_eq : f = f' := Subtype.ext hval.2
      subst hb_eq; subst hf_eq
      refine ⟨hb₀.mono hb_le, fun x => ?_⟩
      let K := max n m
      have hnK : n ≤ K := Nat.le_max_left n m
      have hmK : m ≤ K := Nat.le_max_right n m
      have hstep1 : (f.app x).T ≤ ((f.lift K hnK).app (x.lift K hnK)).T := by
        rw [← WShapeFun.lift_app f x hnK]; exact (TShape.lift_eqv hnK).1
      have hstep2 : ((f.lift K hnK).app (x.lift K hnK)).T ≤ ((g.lift K hmK).app (x.lift K hnK)).T :=
        WShape.le_to_T (WShapeFun.app_mono_l hf_le (x.lift K hnK))
      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := (g.lift K hmK).2.app_spec (x.lift K hnK).2
      obtain ⟨⟨ox, oy⟩, hom, hp⟩ := List.mem_map.1 hm0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      let oxw : WShape m := ⟨ox, (g.2.2 (ox, oy) hom).1⟩
      let oyw : WShape m := ⟨oy, (g.2.2 (ox, oy) hom).2⟩
      obtain ⟨p, hp_le, hp_ty, hp_app⟩ := hd.app_witness oxw
      have hle_y : ((g.lift K hmK).app (x.lift K hnK)).T ≤ (g.app p).T := by
        have heq' : (g.lift K hmK).app (x.lift K hnK) = oyw.lift K hmK := Subtype.ext heq0
        rw [heq']
        exact TShape.le_trans (TShape.lift_eqv hmK).2
          (WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := oxw) (y := oyw) hom) hp_app))
      have hp_le_x : p.T ≤ x.T :=
        TShape.le_trans (WShape.le_to_T hp_le) ((TShape.LE.def hmK hnK).2 hx0)
      have hle_c : (f.app x).T ≤ c p :=
        TShape.le_trans hstep1 (TShape.le_trans hstep2 (TShape.le_trans hle_y
          (TShape.le_trans (hfc p hp_ty) (eraseS0_le (c p)))))
      exact ((hc p hp_ty).mono hle_c).mono_l ((Valuation.LE.refl ρ).push hp_le_x)

theorem forallE_inv {ρ : Valuation} {n : Nat} {b : WShape n} {f : WShapeFun n} {B F : Expr}
    (h : PiEqLE ρ (WShape.forallE b f).T (.forallE B F)) :
    PiEqLE ρ b.T B ∧ ∀ {a : WShape n} {A : Expr},
      PiEqLE ρ a.T A → PiEqLE ρ (f.app a).T (F.inst A) :=
  ⟨(forallE_inv' h).1, fun ha => inst_of ((forallE_inv' h).2 _) ha⟩

theorem compat_join {ρ₁ ρ₂ : Valuation} {m₁ m₂ : TShape} {e : Expr}
    (hρ : ρ₁.LE ρ₂) (h1 : PiEqLE ρ₁ m₁ e) (h2 : PiEqLE ρ₂ m₂ e) :
    ∃ hc : m₁.Compat m₂, PiEqLE ρ₂ (TShape.join m₁ m₂ hc) e := by
  have mk : ∀ {ρ : Valuation} {a₁ a₂ m : TShape} {e : Expr},
      a₁ ≤ m → a₂ ≤ m → PiEqLE ρ m e →
      ∃ hc : a₁.Compat a₂, PiEqLE ρ (TShape.join a₁ a₂ hc) e := fun h1 h2 hm =>
    let hc := (TShape.compat_refl _).mono h1 h2
    ⟨hc, hm.mono (TShape.join_lub hc h1 h2)⟩
  have bot_r : ∀ {ρ₁ ρ₂ : Valuation} {m₁ m₂ : TShape} {e : Expr},
      ρ₁.LE ρ₂ → PiEqLE ρ₁ m₁ e → m₂ ≤ TShape.bot →
      ∃ hc : m₁.Compat m₂, PiEqLE ρ₂ (TShape.join m₁ m₂ hc) e := fun hρ h1 hb2 =>
    mk (TShape.le_refl _) (TShape.le_trans hb2 (TShape.bot_le _)) (h1.mono_l hρ)
  induction h1 generalizing ρ₂ m₂ with
  | bot hb1 =>
    exact mk (TShape.le_trans hb1 (TShape.bot_le _)) (TShape.le_refl _) h2
  | bvar hb1 =>
    exact mk (TShape.le_trans hb1 (hρ _)) (bvar_iff.1 h2) (.bvar (TShape.le_refl _))
  | sort hb1 =>
    exact mk hb1 (sort_le h2) (.sort (TShape.le_refl _))
  | constC hb1 =>
    exact mk hb1 (constC_le h2) (.constC (TShape.le_refl _))
  | app _ _ hb₁ ihf iha =>
    cases h2 with
    | bot hb2 => exact bot_r hρ (.app ‹_› ‹_› hb₁) hb2
    | app hf₂ ha₂ hb₂ =>
      obtain ⟨hcf, hfj⟩ := ihf hρ hf₂
      obtain ⟨hca, haj⟩ := iha hρ ha₂
      exact mk (TShape.le_trans hb₁ (TShape.app_mono (TShape.join_le_l hcf) (TShape.join_le_l hca)))
        (TShape.le_trans hb₂ (TShape.app_mono (TShape.join_le_r hcf) (TShape.join_le_r hca)))
        (.app hfj haj (TShape.le_refl _))
  | @lam _ n₁ a₁ f₁ m₁ A F ha₁ hd₁ hbody₁ hle₁ iha ihb =>
    cases h2 with
    | bot hb2 => exact bot_r hρ (.lam ha₁ hd₁ hbody₁ hle₁) hb2
    | @lam _ n₂ a₂ f₂ m₂ _ _ ha₂ hd₂ hbody₂ hle₂ =>
      obtain ⟨hca, haJ⟩ := iha hρ ha₂
      let k := max n₁ n₂
      have le1 : n₁ ≤ k := Nat.le_max_left n₁ n₂
      have le2 : n₂ ≤ k := Nat.le_max_right n₁ n₂
      have hC : ∀ (x₁ y₁ : WShape n₁) (x₂ y₂ : WShape n₂),
          (x₁.1, y₁.1) ∈ f₁.1 → (x₂.1, y₂.1) ∈ f₂.1 → (hcx : x₁.T.Compat x₂.T) →
          ∃ hcy : y₁.T.Compat y₂.T,
            PiEqLE (ρ₂.push (TShape.join x₁.T x₂.T hcx)) (TShape.join y₁.T y₂.T hcy) F := by
        intro x₁ y₁ x₂ y₂ hm₁ hm₂ hcx
        obtain ⟨x₁', hx1le, hx1ty, hx1app⟩ := hd₁.app_witness x₁
        obtain ⟨x₂', hx2le, hx2ty, hx2app⟩ := hd₂.app_witness x₂
        have hx1leT := TShape.le_trans (WShape.le_to_T hx1le) (TShape.join_le_l hcx)
        have hx2leT := TShape.le_trans (WShape.le_to_T hx2le) (TShape.join_le_r hcx)
        have hi2 := (hbody₂ x₂' hx2ty).mono_l ((Valuation.LE.refl ρ₂).push hx2leT)
        obtain ⟨hc', hj'⟩ := ihb x₁' hx1ty (hρ.push hx1leT) hi2
        have hy1_le := WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := x₁) (y := y₁) hm₁) hx1app)
        have hy2_le := WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := x₂) (y := y₂) hm₂) hx2app)
        exact mk (TShape.le_trans hy1_le (TShape.join_le_l hc'))
          (TShape.le_trans hy2_le (TShape.join_le_r hc')) hj'
      have hcf : (f₁.lift k le1).Compat (f₂.lift k le2) := by
        refine ShapeFun.Compat.iff.2 fun x₁ y₁ hm₁ x₂ y₂ hm₂ hcx => ?_
        obtain ⟨⟨ox₁, oy₁⟩, hom₁, hp₁⟩ := List.mem_map.1 hm₁
        obtain ⟨⟨ox₂, oy₂⟩, hom₂, hp₂⟩ := List.mem_map.1 hm₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂
        let ox1w : WShape n₁ := ⟨ox₁, (f₁.2.2 (ox₁, oy₁) hom₁).1⟩
        let oy1w : WShape n₁ := ⟨oy₁, (f₁.2.2 (ox₁, oy₁) hom₁).2⟩
        let ox2w : WShape n₂ := ⟨ox₂, (f₂.2.2 (ox₂, oy₂) hom₂).1⟩
        let oy2w : WShape n₂ := ⟨oy₂, (f₂.2.2 (ox₂, oy₂) hom₂).2⟩
        have hcxT : ox1w.T.Compat ox2w.T := (TShape.Compat.def le1 le2).2 hcx
        obtain ⟨hcy, _⟩ := hC ox1w oy1w ox2w oy2w hom₁ hom₂ hcxT
        exact (TShape.Compat.def le1 le2).1 hcy
      let fJ := (f₁.lift k le1).join (f₂.lift k le2) hcf
      have hcaW : (a₁.lift k le1).Compat (a₂.lift k le2) := (TShape.Compat.def le1 le2).1 hca
      let aJW : WShape k := (a₁.lift k le1).join (a₂.lift k le2) hcaW
      have hdJ : WShape.HasDom fJ aJW :=
        WShape.HasDom.join hcf hcaW ((WShape.HasDom.lift_iff le1).2 hd₁) ((WShape.HasDom.lift_iff le2).2 hd₂)
      have hbodyJ : ∀ x : WShape k, x.HasType aJW → PiEqLE (ρ₂.push x.T) (fJ.app x).T F := by
        intro x _
        obtain ⟨x1, y1, hm1, hx1, heq1, _⟩ := (f₁.lift k le1).2.app_spec x.2
        obtain ⟨x2, y2, hm2, hx2, heq2, _⟩ := (f₂.lift k le2).2.app_spec x.2
        obtain ⟨⟨ox₁, oy₁⟩, hom₁, hp₁⟩ := List.mem_map.1 hm1
        obtain ⟨⟨ox₂, oy₂⟩, hom₂, hp₂⟩ := List.mem_map.1 hm2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂
        let ox1w : WShape n₁ := ⟨ox₁, (f₁.2.2 (ox₁, oy₁) hom₁).1⟩
        let oy1w : WShape n₁ := ⟨oy₁, (f₁.2.2 (ox₁, oy₁) hom₁).2⟩
        let ox2w : WShape n₂ := ⟨ox₂, (f₂.2.2 (ox₂, oy₂) hom₂).1⟩
        let oy2w : WShape n₂ := ⟨oy₂, (f₂.2.2 (ox₂, oy₂) hom₂).2⟩
        have hx1T : ox1w.T ≤ x.T :=
          (TShape.LE.def le1 (Nat.le_refl k)).2 (by dsimp only [WShape.T]; rw [WShape.lift_self]; exact hx1)
        have hx2T : ox2w.T ≤ x.T :=
          (TShape.LE.def le2 (Nat.le_refl k)).2 (by dsimp only [WShape.T]; rw [WShape.lift_self]; exact hx2)
        have hcxT : ox1w.T.Compat ox2w.T := (TShape.compat_refl x.T).mono hx1T hx2T
        obtain ⟨hcy, hjy⟩ := hC ox1w oy1w ox2w oy2w hom₁ hom₂ hcxT
        have hfj_le : (fJ.app x).T ≤ TShape.join oy1w.T oy2w.T hcy := by
          have hstep := WShapeFun.app_join_le hcf x
          have hcyW := WShapeFun.app_compat hcf x
          have h1eq : (f₁.lift k le1).app x = oy1w.lift k le1 := Subtype.ext heq1
          have h2eq : (f₂.lift k le2).app x = oy2w.lift k le2 := Subtype.ext heq2
          refine (TShape.LE.def (Nat.le_refl k) (Nat.le_refl k)).2 ?_
          dsimp only [WShape.T, TShape.join]; rw [WShape.lift_self, WShape.lift_self]
          exact WShape.le_trans hstep (by
            have : (((f₁.lift k le1).app x).join ((f₂.lift k le2).app x) hcyW).1 =
              (oy1w.lift k le1).1.join (oy2w.lift k le2).1 := by simp [WShape.join, h1eq, h2eq]
            change (WShape.join ((f₁.lift k le1).app x) ((f₂.lift k le2).app x) hcyW).1 ≤ _
            rw [this]; exact Shape.le_refl _)
        exact (hjy.mono hfj_le).mono_l ((Valuation.LE.refl ρ₂).push (TShape.join_lub hcxT hx1T hx2T))
      refine mk ?_ ?_ (.lam haJ hdJ hbodyJ (TShape.le_refl _))
      · refine TShape.le_trans hle₁ (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ le1)).1 ?_)
        rw [WShape.lift_lam' le1]
        exact WShape.le_to_T (WShape.lam'_le_lam' (WShapeFun.join_le_l hcf))
      · refine TShape.le_trans hle₂ (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ le2)).1 ?_)
        rw [WShape.lift_lam' le2]
        exact WShape.le_to_T (WShape.lam'_le_lam' (WShapeFun.join_le_r hcf))
  | @forallE _ n₁ b₁ b₁' f₁ m₁ B F c₁ hb₁ hb₁' hd₁ hc₁ hfc₁ hle₁ ihb ihb' ihbody =>
    cases h2 with
    | bot hb2 => exact bot_r hρ (.forallE c₁ hb₁ hb₁' hd₁ hc₁ hfc₁ hle₁) hb2
    | @forallE _ n₂ b₂ b₂' f₂ m₂ _ _ c₂ hb₂ hb₂' hd₂ hc₂ hfc₂ hle₂ =>
      obtain ⟨hcb, hbJ⟩ := ihb hρ hb₂
      obtain ⟨hcb', hb'J⟩ := ihb' hρ hb₂'
      let k := max n₁ n₂
      have le1 : n₁ ≤ k := Nat.le_max_left n₁ n₂
      have le2 : n₂ ≤ k := Nat.le_max_right n₁ n₂
      have hC : ∀ (x₁ y₁ : WShape n₁) (x₂ y₂ : WShape n₂),
          (x₁.1, y₁.1) ∈ f₁.1 → (x₂.1, y₂.1) ∈ f₂.1 → (hcx : x₁.T.Compat x₂.T) →
          ∃ hcy : y₁.T.Compat y₂.T, ∃ c : TShape,
            PiEqLE (ρ₂.push (TShape.join x₁.T x₂.T hcx)) c F ∧
            TShape.join y₁.T y₂.T hcy ≤ eraseS0 c := by
        intro x₁ y₁ x₂ y₂ hm₁ hm₂ hcx
        obtain ⟨x₁', hx1le, hx1ty, hx1app⟩ := hd₁.app_witness x₁
        obtain ⟨x₂', hx2le, hx2ty, hx2app⟩ := hd₂.app_witness x₂
        have hx1leT := TShape.le_trans (WShape.le_to_T hx1le) (TShape.join_le_l hcx)
        have hx2leT := TShape.le_trans (WShape.le_to_T hx2le) (TShape.join_le_r hcx)
        have hc2' := (hc₂ x₂' hx2ty).mono_l ((Valuation.LE.refl ρ₂).push hx2leT)
        obtain ⟨hcc, hcj⟩ := ihbody x₁' hx1ty (hρ.push hx1leT) hc2'
        have hy1_le := TShape.le_trans
          (WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := x₁) (y := y₁) hm₁) hx1app))
          (TShape.le_trans (hfc₁ x₁' hx1ty) (eraseS0_mono (TShape.join_le_l hcc)))
        have hy2_le := TShape.le_trans
          (WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := x₂) (y := y₂) hm₂) hx2app))
          (TShape.le_trans (hfc₂ x₂' hx2ty) (eraseS0_mono (TShape.join_le_r hcc)))
        have hcy : y₁.T.Compat y₂.T := (TShape.compat_refl _).mono hy1_le hy2_le
        exact ⟨hcy, TShape.join (c₁ x₁') (c₂ x₂') hcc, hcj, TShape.join_lub hcy hy1_le hy2_le⟩
      have hcf : (f₁.lift k le1).Compat (f₂.lift k le2) := by
        refine ShapeFun.Compat.iff.2 fun x₁ y₁ hm₁ x₂ y₂ hm₂ hcx => ?_
        obtain ⟨⟨ox₁, oy₁⟩, hom₁, hp₁⟩ := List.mem_map.1 hm₁
        obtain ⟨⟨ox₂, oy₂⟩, hom₂, hp₂⟩ := List.mem_map.1 hm₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂
        let ox1w : WShape n₁ := ⟨ox₁, (f₁.2.2 (ox₁, oy₁) hom₁).1⟩
        let oy1w : WShape n₁ := ⟨oy₁, (f₁.2.2 (ox₁, oy₁) hom₁).2⟩
        let ox2w : WShape n₂ := ⟨ox₂, (f₂.2.2 (ox₂, oy₂) hom₂).1⟩
        let oy2w : WShape n₂ := ⟨oy₂, (f₂.2.2 (ox₂, oy₂) hom₂).2⟩
        have hcxT : ox1w.T.Compat ox2w.T := (TShape.Compat.def le1 le2).2 hcx
        obtain ⟨hcy, _⟩ := hC ox1w oy1w ox2w oy2w hom₁ hom₂ hcxT
        exact (TShape.Compat.def le1 le2).1 hcy
      let fJ := (f₁.lift k le1).join (f₂.lift k le2) hcf
      have hcbW : (b₁.lift k le1).Compat (b₂.lift k le2) := (TShape.Compat.def le1 le2).1 hcb
      have hcb'W : (b₁'.lift k le1).Compat (b₂'.lift k le2) := (TShape.Compat.def le1 le2).1 hcb'
      let bJW : WShape k := (b₁.lift k le1).join (b₂.lift k le2) hcbW
      let b'JW : WShape k := (b₁'.lift k le1).join (b₂'.lift k le2) hcb'W
      have hdJ : WShape.HasDom fJ b'JW :=
        WShape.HasDom.join hcf hcb'W ((WShape.HasDom.lift_iff le1).2 hd₁) ((WShape.HasDom.lift_iff le2).2 hd₂)
      have hbodyJ : ∀ x : WShape k,
          ∃ c : TShape, PiEqLE (ρ₂.push x.T) c F ∧ (fJ.app x).T ≤ eraseS0 c := by
        intro x
        obtain ⟨x1, y1, hm1, hx1, heq1, _⟩ := (f₁.lift k le1).2.app_spec x.2
        obtain ⟨x2, y2, hm2, hx2, heq2, _⟩ := (f₂.lift k le2).2.app_spec x.2
        obtain ⟨⟨ox₁, oy₁⟩, hom₁, hp₁⟩ := List.mem_map.1 hm1
        obtain ⟨⟨ox₂, oy₂⟩, hom₂, hp₂⟩ := List.mem_map.1 hm2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₂
        let ox1w : WShape n₁ := ⟨ox₁, (f₁.2.2 (ox₁, oy₁) hom₁).1⟩
        let oy1w : WShape n₁ := ⟨oy₁, (f₁.2.2 (ox₁, oy₁) hom₁).2⟩
        let ox2w : WShape n₂ := ⟨ox₂, (f₂.2.2 (ox₂, oy₂) hom₂).1⟩
        let oy2w : WShape n₂ := ⟨oy₂, (f₂.2.2 (ox₂, oy₂) hom₂).2⟩
        have hx1T : ox1w.T ≤ x.T :=
          (TShape.LE.def le1 (Nat.le_refl k)).2 (by dsimp only [WShape.T]; rw [WShape.lift_self]; exact hx1)
        have hx2T : ox2w.T ≤ x.T :=
          (TShape.LE.def le2 (Nat.le_refl k)).2 (by dsimp only [WShape.T]; rw [WShape.lift_self]; exact hx2)
        have hcxT : ox1w.T.Compat ox2w.T := (TShape.compat_refl x.T).mono hx1T hx2T
        obtain ⟨hcy, c, hc, hj_le⟩ := hC ox1w oy1w ox2w oy2w hom₁ hom₂ hcxT
        have hfj_le : (fJ.app x).T ≤ TShape.join oy1w.T oy2w.T hcy := by
          have hstep := WShapeFun.app_join_le hcf x
          have hcyW := WShapeFun.app_compat hcf x
          have h1eq : (f₁.lift k le1).app x = oy1w.lift k le1 := Subtype.ext heq1
          have h2eq : (f₂.lift k le2).app x = oy2w.lift k le2 := Subtype.ext heq2
          refine (TShape.LE.def (Nat.le_refl k) (Nat.le_refl k)).2 ?_
          dsimp only [WShape.T, TShape.join]; rw [WShape.lift_self, WShape.lift_self]
          exact WShape.le_trans hstep (by
            have : (((f₁.lift k le1).app x).join ((f₂.lift k le2).app x) hcyW).1 =
              (oy1w.lift k le1).1.join (oy2w.lift k le2).1 := by simp [WShape.join, h1eq, h2eq]
            change (WShape.join ((f₁.lift k le1).app x) ((f₂.lift k le2).app x) hcyW).1 ≤ _
            rw [this]; exact Shape.le_refl _)
        exact ⟨c, hc.mono_l ((Valuation.LE.refl ρ₂).push (TShape.join_lub hcxT hx1T hx2T)),
          TShape.le_trans hfj_le hj_le⟩
      refine mk ?_ ?_ (.forallE (fun x => Classical.choose (hbodyJ x)) hbJ hb'J hdJ
        (fun x _ => (Classical.choose_spec (hbodyJ x)).1)
        (fun x _ => (Classical.choose_spec (hbodyJ x)).2) (TShape.le_refl _))
      · refine TShape.le_trans hle₁ (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ le1)).1 ?_)
        rw [WShape.lift_forallE le1]
        exact WShape.le_to_T (Bool.and_eq_true_iff.2 ⟨WShape.join_le_l hcbW, WShapeFun.join_le_l hcf⟩)
      · refine TShape.le_trans hle₂ (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ le2)).1 ?_)
        rw [WShape.lift_forallE le2]
        exact WShape.le_to_T (Bool.and_eq_true_iff.2 ⟨WShape.join_le_r hcbW, WShapeFun.join_le_r hcf⟩)

theorem compat {ρ : Valuation} {m₁ m₂ : TShape} {e : Expr}
    (h1 : PiEqLE ρ m₁ e) (h2 : PiEqLE ρ m₂ e) : m₁.Compat m₂ :=
  (compat_join (Valuation.LE.refl ρ) h1 h2).1

theorem join {ρ : Valuation} {m₁ m₂ : TShape} {e : Expr}
    (h1 : PiEqLE ρ m₁ e) (h2 : PiEqLE ρ m₂ e) :
    PiEqLE ρ (TShape.join m₁ m₂ (compat h1 h2)) e :=
  (compat_join (Valuation.LE.refl ρ) h1 h2).2

theorem subst_inv {ρ : Valuation} {m : TShape} {M : Expr} {σ : Subst}
    (h : PiEqLE ρ m (esubst σ M)) :
    ∃ ρ', PiEqLE ρ' m M ∧ ∀ i, PiEqLE ρ (ρ' i) (σ i) := by
  have bvarCase : ∀ {ρ : Valuation} {m : TShape} {j : Nat} {σ : Subst},
      PiEqLE ρ m (σ j) →
      ∃ ρ', PiEqLE ρ' m (.bvar j) ∧ ∀ i, PiEqLE ρ (ρ' i) (σ i) := by
    intro ρ m j σ hN
    refine ⟨fun k => if k = j then m else TShape.bot, .bvar (by simp [TShape.le_refl]), fun k => ?_⟩
    by_cases hk : k = j
    · subst hk; simpa using hN
    · simp [hk]; exact .bot (TShape.le_refl _)
  generalize heq : esubst σ M = N at h
  induction h generalizing M σ with
  | bot hb => exact ⟨Valuation.nil, .bot hb, fun _ => .bot (TShape.le_refl _)⟩
  | bvar hb =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .bvar hb)
    | _ => cases heq
  | sort hb =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .sort hb)
    | sort l => cases heq; exact ⟨Valuation.nil, .sort hb, fun _ => .bot (TShape.le_refl _)⟩
    | _ => cases heq
  | constC hb =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .constC hb)
    | const c ls =>
      cases heq; exact ⟨Valuation.nil, .constC hb, fun _ => .bot (TShape.le_refl _)⟩
    | _ => cases heq
  | app hf ha hb ihf iha =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .app hf ha hb)
    | app F' X' =>
      cases heq
      obtain ⟨ρ₁, hF, hσ₁⟩ := ihf rfl
      obtain ⟨ρ₂, hX, hσ₂⟩ := iha rfl
      have hc : ρ₁.Compat ρ₂ := fun i => compat (hσ₁ i) (hσ₂ i)
      refine ⟨ρ₁.join ρ₂ hc, .app (hF.mono_l (Valuation.join_le_l hc))
        (hX.mono_l (Valuation.join_le_r hc)) hb, fun i => join (hσ₁ i) (hσ₂ i)⟩
    | _ => cases heq
  | @lam ρ n a f m A F ha hd hbody hle iha ihb =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .lam ha hd hbody hle)
    | lam A' F' =>
      cases heq
      have hpair : ∀ (p : Shape n × Shape n) (hp : p ∈ f.1),
          ∃ ρ', PiEqLE ρ' (WShape.T ⟨p.2, (f.2.2 p hp).2⟩) F' ∧
          ∀ i, PiEqLE (ρ.push (WShape.T ⟨p.1, (f.2.2 p hp).1⟩)) (ρ' i) (σ.lift i) := by
        intro p hp
        let p1w : WShape n := ⟨p.1, (f.2.2 p hp).1⟩
        let p2w : WShape n := ⟨p.2, (f.2.2 p hp).2⟩
        obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd.app_witness p1w
        obtain ⟨ρx, hFx, hσx⟩ := ihb x' hx'ty rfl
        have hple := WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := p1w) (y := p2w) hp) hx'app)
        exact ⟨ρx, hFx.mono hple, fun i => (hσx i).mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hx'le))⟩
      obtain ⟨ρA, hA', hσA⟩ := iha rfl
      have hfold : ∀ (fl : List (Shape n × Shape n)) (hsub : ∀ p ∈ fl, p ∈ f.1),
          ∃ ρ', PiEqLE ρ' a.T A' ∧ (∀ i, PiEqLE ρ (ρ' i) (σ i)) ∧
            ∀ (p : Shape n × Shape n) (hp : p ∈ fl),
              PiEqLE (ρ'.push (WShape.T ⟨p.1, (f.2.2 p (hsub p hp)).1⟩))
                (WShape.T ⟨p.2, (f.2.2 p (hsub p hp)).2⟩) F' := by
        intro fl
        induction fl with
        | nil => intro _; exact ⟨ρA, hA', hσA, fun _ h => absurd h List.not_mem_nil⟩
        | cons p fl ih =>
          intro hsub
          obtain ⟨ρ₁, hFp, hσ₁⟩ := hpair p (hsub p List.mem_cons_self)
          obtain ⟨ρ₂, hA₂, hσ₂, htl⟩ := ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))
          let ρ₁' : Valuation := fun i => ρ₁ (i + 1)
          have hσ₁' : ∀ i, PiEqLE ρ (ρ₁' i) (σ i) := fun i => weak_iff.1 (hσ₁ (i + 1))
          have hc : ρ₁'.Compat ρ₂ := fun i => compat (hσ₁' i) (hσ₂ i)
          refine ⟨ρ₁'.join ρ₂ hc, hA₂.mono_l (Valuation.join_le_r hc),
            fun i => join (hσ₁' i) (hσ₂ i), fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · refine hFp.mono_l fun i => ?_
            cases i with
            | zero =>
              have h0 := hσ₁ 0; simp only [Subst.lift] at h0
              have hle : ρ₁ 0 ≤ _ := bvar_iff.1 h0; exact hle
            | succ j => exact Valuation.join_le_l hc j
          · exact (htl q hq').mono_l ((Valuation.join_le_r hc).push (TShape.le_refl _))
      obtain ⟨ρ', hA', hσ', hF'⟩ := hfold f.1 (fun _ h => h)
      refine ⟨ρ', .lam hA' hd (fun x _ => ?_) hle, hσ'⟩
      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f.2.app_spec x.2
      have hfx : f.app x = ⟨y0, (f.2.2 (x0, y0) hm0).2⟩ := Subtype.ext heq0
      rw [hfx]
      exact (hF' (x0, y0) hm0).mono_l
        ((Valuation.LE.refl ρ').push (WShape.le_to_T (x := ⟨x0, (f.2.2 (x0, y0) hm0).1⟩) hx0))
    | _ => cases heq
  | @forallE ρ n b b' f m B F c hb hb' hd hc hfc hle ihb ihb' ihbody =>
    cases M with
    | bvar j => exact bvarCase (by simp only [esubst] at heq; rw [heq]; exact .forallE c hb hb' hd hc hfc hle)
    | forallE B' F' =>
      cases heq
      have hpair : ∀ (p : Shape n × Shape n) (hp : p ∈ f.1),
          ∃ ρ' cp, PiEqLE ρ' cp F' ∧
            (WShape.T ⟨p.2, (f.2.2 p hp).2⟩) ≤ eraseS0 cp ∧
            ∀ i, PiEqLE (ρ.push (WShape.T ⟨p.1, (f.2.2 p hp).1⟩)) (ρ' i) (σ.lift i) := by
        intro p hp
        let p1w : WShape n := ⟨p.1, (f.2.2 p hp).1⟩
        let p2w : WShape n := ⟨p.2, (f.2.2 p hp).2⟩
        obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd.app_witness p1w
        obtain ⟨ρx, hFx, hσx⟩ := ihbody x' hx'ty rfl
        have hple := TShape.le_trans
          (WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := p1w) (y := p2w) hp) hx'app))
          (hfc x' hx'ty)
        exact ⟨ρx, c x', hFx, hple,
          fun i => (hσx i).mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hx'le))⟩
      obtain ⟨ρ₁, hB₁, hσ₁⟩ := ihb rfl
      obtain ⟨ρ₂, hB₂, hσ₂⟩ := ihb' rfl
      have hc0 : ρ₁.Compat ρ₂ := fun i => compat (hσ₁ i) (hσ₂ i)
      let ρ0 := ρ₁.join ρ₂ hc0
      have hfold : ∀ (fl : List (Shape n × Shape n)) (hsub : ∀ p ∈ fl, p ∈ f.1),
          ∃ ρ', PiEqLE ρ' b.T B' ∧ PiEqLE ρ' b'.T B' ∧
            (∀ i, PiEqLE ρ (ρ' i) (σ i)) ∧
            ∀ (p : Shape n × Shape n) (hp : p ∈ fl),
              ∃ cp : TShape,
                PiEqLE (ρ'.push (WShape.T ⟨p.1, (f.2.2 p (hsub p hp)).1⟩)) cp F' ∧
                (WShape.T ⟨p.2, (f.2.2 p (hsub p hp)).2⟩) ≤ eraseS0 cp := by
        intro fl
        induction fl with
        | nil =>
          intro _
          exact ⟨ρ0, hB₁.mono_l (Valuation.join_le_l hc0), hB₂.mono_l (Valuation.join_le_r hc0),
            fun i => join (hσ₁ i) (hσ₂ i), fun _ h => absurd h List.not_mem_nil⟩
        | cons p fl ih =>
          intro hsub
          obtain ⟨ρp, cp, hFp, hp_le, hσp⟩ := hpair p (hsub p List.mem_cons_self)
          obtain ⟨ρr, hBr, hBr', hσr, htl⟩ := ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))
          let ρp' : Valuation := fun i => ρp (i + 1)
          have hσp' : ∀ i, PiEqLE ρ (ρp' i) (σ i) := fun i => weak_iff.1 (hσp (i + 1))
          have hc : ρp'.Compat ρr := fun i => compat (hσp' i) (hσr i)
          refine ⟨ρp'.join ρr hc, hBr.mono_l (Valuation.join_le_r hc),
            hBr'.mono_l (Valuation.join_le_r hc), fun i => join (hσp' i) (hσr i), fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · refine ⟨cp, hFp.mono_l fun i => ?_, hp_le⟩
            cases i with
            | zero =>
              have h0 := hσp 0; simp only [Subst.lift] at h0
              have hle : ρp 0 ≤ _ := bvar_iff.1 h0; exact hle
            | succ j => exact Valuation.join_le_l hc j
          · obtain ⟨cq, hcq, hqle⟩ := htl q hq'
            exact ⟨cq, hcq.mono_l ((Valuation.join_le_r hc).push (TShape.le_refl _)), hqle⟩
      obtain ⟨ρ', hB', hB'', hσ', hF'⟩ := hfold f.1 (fun _ h => h)
      have hF_all : ∀ x : WShape n,
          ∃ cp : TShape, PiEqLE (ρ'.push x.T) cp F' ∧ (f.app x).T ≤ eraseS0 cp := by
        intro x
        obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f.2.app_spec x.2
        have hfx : f.app x = ⟨y0, (f.2.2 (x0, y0) hm0).2⟩ := Subtype.ext heq0
        rw [hfx]
        obtain ⟨cp, hcp, hyle⟩ := hF' (x0, y0) hm0
        exact ⟨cp, hcp.mono_l
          ((Valuation.LE.refl ρ').push (WShape.le_to_T (x := ⟨x0, (f.2.2 (x0, y0) hm0).1⟩) hx0)),
          hyle⟩
      exact ⟨ρ', .forallE (fun x => Classical.choose (hF_all x)) hB' hB'' hd
        (fun x _ => (Classical.choose_spec (hF_all x)).1)
        (fun x _ => (Classical.choose_spec (hF_all x)).2) hle, hσ'⟩
    | _ => cases heq

theorem subst_iff {ρ : Valuation} {m : TShape} {M : Expr} {σ : Subst} :
    PiEqLE ρ m (esubst σ M) ↔ ∃ ρ', PiEqLE ρ' m M ∧ ∀ i, PiEqLE ρ (ρ' i) (σ i) :=
  ⟨subst_inv, fun ⟨_, hM, hσ⟩ => subst_of hM hσ⟩

theorem inst_iff {ρ : Valuation} {m : TShape} {F A : Expr} :
    PiEqLE ρ m (F.inst A) ↔ ∃ a, PiEqLE (ρ.push a) m F ∧ PiEqLE ρ a A := by
  constructor
  · intro h
    rw [inst_eq_esubst, Subst.liftAt_zero] at h
    obtain ⟨ρ', hF, hσ⟩ := subst_iff.1 h
    refine ⟨ρ' 0, hF.mono_l ?_, hσ 0⟩
    intro i; cases i with
    | zero => exact TShape.le_refl _
    | succ j =>
      have hj := hσ (j + 1); simp only [Subst.cons, Subst.id] at hj
      have hle : ρ' (j + 1) ≤ ρ j := bvar_iff.1 hj; exact hle
  · rintro ⟨a, hF, hA⟩; exact inst_of hF hA

end PiEqLE

/-- Relational typing witness for `PiEqLE`. -/
def PiEqInterpTyped (ρ : Valuation) (m : TShape) (M A : Expr) : Prop :=
  ∃ m' a, m ≤ m' ∧ PiEqLE ρ m' M ∧ PiEqLE ρ a A ∧ m'.HasType a

theorem PiEqInterpTyped.bot {ρ : Valuation} {m : TShape} {M A : Expr} (hb : m ≤ TShape.bot) :
    PiEqInterpTyped ρ m M A :=
  ⟨TShape.bot, TShape.bot, hb, .bot (TShape.le_refl _), .bot (TShape.le_refl _),
   TShape.HasType.bot_iff.2 (TShape.HasType.bot_iff.2 TShape.HasType.sort_type)⟩

theorem PiEqInterpTyped.hsort' {ρ : Valuation} {A : Expr} {u : VLevel}
    (H : ∀ {a}, PiEqLE ρ a A → PiEqInterpTyped ρ a A (.sort u))
    {a : TShape} (h : PiEqLE ρ a A) :
    ∃ a', a ≤ a' ∧ PiEqLE ρ a' A ∧ a'.HasType (TShape.sort (vlevelNonZero u)) := by
  obtain ⟨a', s, ha', ha'A, hs, ht⟩ := H h
  exact ⟨a', ha', ha'A, TShape.HasType.mono_r (PiEqLE.sort_le hs) TShape.HasType.sort_type ht⟩

/-- Valuation fitting for `PiEqLE`. -/
inductive PiEqFits : List LocalDecl → Valuation → Prop where
  | nil : PiEqFits [] Valuation.nil
  | cdecl {Γ : List LocalDecl} {ρ : Valuation} {A : Expr} {a x : TShape} :
      PiEqFits Γ ρ →
      PiEqLE ρ a (stripExpr Γ A) →
      x.HasType a →
      PiEqFits (.cdecl A :: Γ) (ρ.push x)
  | ldecl {Γ : List LocalDecl} {ρ : Valuation} {A v : Expr} :
      PiEqFits Γ ρ →
      (∀ {m}, PiEqLE ρ m (stripExpr Γ v) → PiEqInterpTyped ρ m (stripExpr Γ v) (stripExpr Γ A)) →
      PiEqFits (.ldecl A v :: Γ) ρ

theorem PiEqFits.bvar {Γ : List LocalDecl} {ρ : Valuation} (W : PiEqFits Γ ρ)
    {i : Nat} {A : Expr} (h : LocalTyLookup Γ i A) {m : TShape}
    (hm : PiEqLE ρ m (stripExpr Γ (.bvar i))) :
    PiEqInterpTyped ρ m (stripExpr Γ (.bvar i)) (stripExpr Γ A) := by
  induction W generalizing i A m with
  | nil => cases h
  | @cdecl Γ ρ B a x _ ha hx ih =>
    cases h with
    | zeroC =>
      rw [stripExpr_bvar_zero_cdecl] at hm ⊢
      rw [stripExpr_lift_cdecl]
      exact ⟨x, a, PiEqLE.bvar_iff.1 hm, .bvar (TShape.le_refl _), ha.weak, hx⟩
    | succ h' =>
      rw [stripExpr_bvar_succ_cdecl] at hm ⊢
      rw [stripExpr_lift_cdecl]
      obtain ⟨m', b, hm', hm'i, hb, ht⟩ := ih h' (PiEqLE.weak_iff.1 hm)
      exact ⟨m', b, hm', hm'i.weak, hb.weak, ht⟩
  | @ldecl Γ ρ B v _ hv ih =>
    cases h with
    | zeroL =>
      rw [stripExpr_bvar_zero_ldecl] at hm ⊢
      rw [stripExpr_lift_ldecl]
      exact hv hm
    | succ h' =>
      rw [stripExpr_bvar_succ_ldecl] at hm ⊢
      rw [stripExpr_lift_ldecl]
      exact ih h' hm

private theorem WShape.HasDom.piEq_join_self {n : Nat} {f₁ f₂ : WShapeFun n} {a : WShape n}
    (hcf : f₁.Compat f₂) (h1 : WShape.HasDom f₁ a) (h2 : WShape.HasDom f₂ a) :
    WShape.HasDom (f₁.join f₂ hcf) a :=
  (WShape.HasDom.join hcf (WShape.compat_refl a) h1 h2).mono_r
    (WShape.join_lub _ (WShape.le_refl a) (WShape.le_refl a)) h1.isType

theorem PiEqLE.sound_app {ρ : Valuation} {m : TShape} {F X A B : Expr}
    (H1 : ∀ {m}, PiEqLE ρ m F → PiEqInterpTyped ρ m F (.forallE A B))
    (h1 : PiEqLE ρ m (.app F X)) :
    PiEqInterpTyped ρ m (.app F X) (B.inst X) := by
  by_cases hm : m ≤ TShape.bot
  · exact PiEqInterpTyped.bot hm
  cases h1 with
  | bot hb => exact PiEqInterpTyped.bot hb
  | @app _ f a _ _ _ hf ha hle =>
    obtain ⟨f', s', hff', hf', hs', htf'⟩ := H1 hf
    have hf'_nbot : ¬ f' ≤ TShape.bot := fun hb => by
      have h1' := TShape.app_mono (TShape.le_trans hff' hb) (TShape.le_refl a)
      rw [TShape.app_bot_l] at h1'; exact hm (TShape.le_trans hle h1')
    have hs'_nbot : ¬ s' ≤ TShape.bot := fun hb => hf'_nbot (htf'.bot_r hb)
    cases hs' with
    | bot hb => exact absurd hb hs'_nbot
    | @forallE _ n_pi b_pi b_pi' f_pi _ _ _ c_pi hb_pi hb_pi' hd_pi hc_pi hfc_pi hsle =>
      rcases TShape.le_forallE_inv hsle with hsb | ⟨n_s, b_s, f_s, rfl, _, _⟩
      · exact absurd hsb hs'_nbot
      · rcases TShape.HasType.forallE_inv htf' with hfb | ⟨n_g, g, hnz, rfl, hlam⟩
        · exact absurd hfb hf'_nbot
        · let K := max n_g n_s
          let L := max K a.1
          have hKL : K ≤ L := Nat.le_max_left K a.1
          have haL : a.1 ≤ L := Nat.le_max_right K a.1
          have hng : n_g ≤ L := Nat.le_trans (Nat.le_max_left n_g n_s) hKL
          have hns : n_s ≤ L := Nat.le_trans (Nat.le_max_right n_g n_s) hKL
          have hlamL : WShape.HasTypeLam (g.lift L hng) (b_s.lift L hns) (f_s.lift L hns) := by
            have h := (Shape.HasType.lift_iff (n := K + 1) (m := L + 1)
              (x := ShapeS.lam (g.lift K (Nat.le_max_left n_g n_s)).1)
              (a := ShapeS.forallE (b_s.lift K (Nat.le_max_right n_g n_s)).1
                (f_s.lift K (Nat.le_max_right n_g n_s)).1)
              (Nat.succ_le_succ hKL)).2 (Shape.HasType.lam_forallE_iff.2 hlam)
            have h' := Shape.HasType.lam_forallE_iff.1 h
            have hgL : ShapeFun.lift (Shape.lift L) (g.lift K (Nat.le_max_left n_g n_s)).1 =
                (g.lift L hng).1 := congrArg Subtype.val (WShapeFun.lift_lift (Nat.le_max_left n_g n_s) hKL)
            have hbL : (b_s.lift K (Nat.le_max_right n_g n_s)).1.lift L =
                (b_s.lift L hns).1 := congrArg Subtype.val (WShape.lift_lift (Nat.le_max_right n_g n_s) hKL)
            have hfL : ShapeFun.lift (Shape.lift L) (f_s.lift K (Nat.le_max_right n_g n_s)).1 =
                (f_s.lift L hns).1 := congrArg Subtype.val (WShapeFun.lift_lift (Nat.le_max_right n_g n_s) hKL)
            rwa [hgL, hbL, hfL] at h'
          let aL : WShape L := a.2.lift L haL
          have happ_eqv := TShape.app_lam_eqv (g.lift L hng) ((WShapeFun.nonZero_lift_iff hng).2 hnz) aL
          have hglift := TShape.lift_eqv (x := WShape.lam g hnz) (Nat.succ_le_succ hng)
          have hm_le : m ≤ ((g.lift L hng).app aL).T :=
            TShape.le_trans hle
              (TShape.le_trans (TShape.app_mono (TShape.le_trans hff' hglift.1) (TShape.lift_eqv haL).1)
                happ_eqv.1)
          have hm'_app : PiEqLE ρ ((g.lift L hng).app aL).T (.app F X) :=
            .app hf' ha
              (TShape.le_trans happ_eqv.2 (TShape.app_mono hglift.2 (TShape.lift_eqv haL).2))
          have hs'_L : PiEqLE ρ (WShape.forallE (b_s.lift L hns) (f_s.lift L hns)).T (.forallE A B) := by
            have hs_orig : PiEqLE ρ (WShape.forallE b_s f_s).T (.forallE A B) :=
              .forallE c_pi hb_pi hb_pi' hd_pi hc_pi hfc_pi hsle
            have hle_L : (WShape.forallE (b_s.lift L hns) (f_s.lift L hns)).T ≤ (WShape.forallE b_s f_s).T := by
              rw [← WShape.lift_forallE hns]; exact (TShape.lift_eqv (Nat.succ_le_succ hns)).2
            exact hs_orig.mono hle_L
          have ha_out : PiEqLE ρ ((f_s.lift L hns).app aL).T (B.inst X) :=
            hs'_L.forallE_inv.2 (ha.mono (TShape.lift_eqv haL).2)
          exact ⟨((g.lift L hng).app aL).T, ((f_s.lift L hns).app aL).T,
            hm_le, hm'_app, ha_out, TShape.HasType.T_iff.2 (WShape.HasType.app_lam hlamL aL)⟩

theorem PiEqLE.app_lam_le {ρ : Valuation} {m : TShape} {A F X : Expr}
    (h : PiEqLE ρ m (.app (.lam A F) X)) : PiEqLE ρ m (F.inst X) := by
  cases h with
  | bot hb => exact .bot hb
  | @app _ f a _ _ _ hf ha hle =>
    cases hf with
    | bot hb =>
      refine .bot (TShape.le_trans hle ?_)
      have h1 := TShape.app_mono hb (TShape.le_refl a); rwa [TShape.app_bot_l] at h1
    | @lam _ n a_d g _ _ _ ha_d hd hbody hf_le =>
      let k := max n a.1
      have hn : n ≤ k := Nat.le_max_left n a.1
      have ha_k : a.1 ≤ k := Nat.le_max_right n a.1
      have hf_orig : PiEqLE ρ (WShape.lam' g).T (.lam A F) :=
        .lam ha_d hd hbody (TShape.le_refl _)
      have hf_k : PiEqLE ρ (WShape.lam' (g.lift k hn)).T (.lam A F) := by
        refine hf_orig.mono ?_
        rw [← WShape.lift_lam' hn]; exact (TShape.lift_eqv (Nat.succ_le_succ hn)).2
      have hinst := hf_k.lam_inv (ha.mono (TShape.lift_eqv ha_k).2)
      have hm_le : m ≤ ((g.lift k hn).app (a.2.lift k ha_k)).T := by
        have hlift_lam : (WShape.lam' g).T ≤ (WShape.lam' (g.lift k hn)).T := by
          rw [← WShape.lift_lam' hn]; exact (TShape.lift_eqv (Nat.succ_le_succ hn)).1
        exact TShape.le_trans hle
          (TShape.le_trans (TShape.app_mono (TShape.le_trans hf_le hlift_lam) (TShape.lift_eqv ha_k).1)
            (TShape.app_lam' (g.lift k hn) (a.2.lift k ha_k)).1)
      exact hinst.mono hm_le

theorem PiEqLE.sound_lam {ρ : Valuation} {m : TShape} {A F B : Expr}
    (H2 : ∀ {a x : TShape}, PiEqLE ρ a A → x.HasType a →
      ∀ {e : TShape}, PiEqLE (ρ.push x) e F → PiEqInterpTyped (ρ.push x) e F B)
    (h1 : PiEqLE ρ m (.lam A F)) :
    PiEqInterpTyped ρ m (.lam A F) (.forallE A B) := by
  by_cases hm : m ≤ TShape.bot
  · exact PiEqInterpTyped.bot hm
  cases h1 with
  | bot hb => exact PiEqInterpTyped.bot hb
  | @lam _ n a f _ _ _ ha hd hbody hle =>
    have hbuild : ∀ (fl : List (Shape n × Shape n)) (hsub : ∀ p ∈ fl, p ∈ f.1),
        ∃ n', ∃ (hnn' : n ≤ n'), ∀ k (hnk : n' ≤ k),
          ∃ f' b : WShapeFun k,
            (∀ (p : Shape n × Shape n) (hp : p ∈ fl),
              WShapeFun.single
                (WShape.lift k (⟨p.1, (f.2.2 p (hsub p hp)).1⟩ : WShape n) (Nat.le_trans hnn' hnk))
                (WShape.lift k (⟨p.2, (f.2.2 p (hsub p hp)).2⟩ : WShape n) (Nat.le_trans hnn' hnk)) ≤ f') ∧
            WShape.HasDom f' (a.lift k (Nat.le_trans hnn' hnk)) ∧
            WShape.HasDom b (a.lift k (Nat.le_trans hnn' hnk)) ∧
            (∀ x : WShape k, x.HasType (a.lift k (Nat.le_trans hnn' hnk)) →
              PiEqLE (ρ.push x.T) (f'.app x).T F) ∧
            (∀ x : WShape k, x.HasType (a.lift k (Nat.le_trans hnn' hnk)) →
              ∃ c : TShape, PiEqLE (ρ.push x.T) c B ∧ (b.app x).T ≤ eraseS0 c) ∧
            (∀ x : WShape k, x.HasType (a.lift k (Nat.le_trans hnn' hnk)) →
              (f'.app x).HasType (b.app x)) := by
      intro fl
      induction fl with
      | nil =>
        intro _
        refine ⟨n, Nat.le_refl n, fun k hnk => ?_⟩
        have haK : (a.lift k hnk).HasType WShape.type := by
          have := (WShape.HasType.lift_iff hnk).2 hd.isType; rwa [WShape.lift_sort] at this
        refine ⟨WShapeFun.bot, WShapeFun.bot, fun _ h => absurd h List.not_mem_nil,
          WShape.HasDom.bot haK, WShape.HasDom.bot haK,
          fun x _ => by rw [WShapeFun.bot_app]; exact .bot (TShape.le_bot.2 rfl),
          fun x _ => ⟨TShape.bot, .bot (TShape.le_refl _), by
            rw [WShapeFun.bot_app]; exact TShape.le_trans (TShape.le_bot.2 rfl) (TShape.bot_le _)⟩,
          fun x _ => by
            rw [WShapeFun.bot_app]
            exact WShape.HasType.bot_iff.2 (WShape.HasType.bot_iff.2 Shape.HasType.sort_type)⟩
      | cons p fl ih =>
        intro hsub
        have hp_mem : p ∈ f.1 := hsub p List.mem_cons_self
        let p1w : WShape n := ⟨p.1, (f.2.2 p hp_mem).1⟩
        let p2w : WShape n := ⟨p.2, (f.2.2 p hp_mem).2⟩
        obtain ⟨k₁, hnk1, H1⟩ := ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))
        obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd.app_witness p1w
        obtain ⟨e', b', hle_e, he', hb', heb'⟩ := H2 ha (TShape.HasType.T_iff.2 hx'ty) (hbody x' hx'ty)
        let b_er : TShape := eraseS0 b'
        have heb_er : e'.HasType b_er := eraseS0_hasType heb'
        let m' := max e'.1 b_er.1
        refine ⟨max k₁ m', Nat.le_trans hnk1 (Nat.le_max_left _ _), fun k hk => ?_⟩
        have hk1 : k₁ ≤ k := Nat.le_trans (Nat.le_max_left k₁ m') hk
        have hmk : m' ≤ k := Nat.le_trans (Nat.le_max_right k₁ m') hk
        have hnk : n ≤ k := Nat.le_trans hnk1 hk1
        have hek : e'.1 ≤ k := Nat.le_trans (Nat.le_max_left _ _) hmk
        have hbk : b_er.1 ≤ k := Nat.le_trans (Nat.le_max_right _ _) hmk
        obtain ⟨f₁, b₁, hsing₁, hd1₁, hd2₁, hi1₁, hi2₁, hi3₁⟩ := H1 k hk1
        let x'k : WShape k := x'.lift k hnk
        let e'k : WShape k := e'.2.lift k hek
        let b'k : WShape k := b_er.2.lift k hbk
        let sf : WShapeFun k := WShapeFun.single x'k e'k
        let sb : WShapeFun k := WShapeFun.single x'k b'k
        have hi1_any : ∀ z : WShape k, PiEqLE (ρ.push z.T) (f₁.app z).T F := fun z =>
          let ⟨z', hz'le, hz'ty, hz'app⟩ := hd1₁.app_witness z
          ((hi1₁ z' hz'ty).mono (WShape.le_to_T hz'app)).mono_l
            ((Valuation.LE.refl ρ).push (WShape.le_to_T hz'le))
        have hi2_any : ∀ z : WShape k, ∃ c : TShape,
            PiEqLE (ρ.push z.T) c B ∧ (b₁.app z).T ≤ eraseS0 c := by
          intro z
          obtain ⟨z', hz'le, hz'ty, hz'app⟩ := hd2₁.app_witness z
          obtain ⟨c, hc, hfc⟩ := hi2₁ z' hz'ty
          exact ⟨c, hc.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hz'le)),
            TShape.le_trans (WShape.le_to_T hz'app) hfc⟩
        have he'_at : PiEqLE (ρ.push x'k.T) e'k.T F :=
          (he'.mono (TShape.lift_eqv hek).2).mono_l ((Valuation.LE.refl ρ).push (TShape.lift_eqv hnk).1)
        have hb'_c : PiEqLE (ρ.push x'k.T) b' B :=
          hb'.mono_l ((Valuation.LE.refl ρ).push (TShape.lift_eqv hnk).1)
        have hbk_le_er : b'k.T ≤ eraseS0 b' := (TShape.lift_eqv hbk).2
        have hcf : f₁.Compat sf := by
          refine WShapeFun.compat_single_iff.2 fun u v huv hux => ?_
          let z : WShape k := u.join x'k hux
          have hcT := PiEqLE.compat (hi1_any z)
            (he'_at.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T (WShape.join_le_r hux))))
          have hcW : (f₁.app z).Compat e'k := by
            have := (TShape.Compat.def (Nat.le_refl k) (Nat.le_refl k)).1 hcT
            dsimp only [WShape.T] at this; rwa [WShape.lift_self, WShape.lift_self] at this
          exact hcW.mono (WShape.le_trans (WShapeFun.app_of_mem (x := u) (y := v) huv)
            (f₁.app_mono_r (WShape.join_le_l hux))) (WShape.le_refl _)
        have hcb : b₁.Compat sb := by
          refine WShapeFun.compat_single_iff.2 fun u v huv hux => ?_
          let z : WShape k := u.join x'k hux
          obtain ⟨c₁, hc₁, hfc₁⟩ := hi2_any z
          have hcc := PiEqLE.compat hc₁
            (hb'_c.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T (WShape.join_le_r hux))))
          have hcT : (b₁.app z).T.Compat b'k.T :=
            hcc.mono (TShape.le_trans hfc₁ (eraseS0_le c₁)) (TShape.le_trans hbk_le_er (eraseS0_le b'))
          have hcW : (b₁.app z).Compat b'k := by
            have := (TShape.Compat.def (Nat.le_refl k) (Nat.le_refl k)).1 hcT
            dsimp only [WShape.T] at this; rwa [WShape.lift_self, WShape.lift_self] at this
          exact hcW.mono (WShape.le_trans (WShapeFun.app_of_mem (x := u) (y := v) huv)
            (b₁.app_mono_r (WShape.join_le_l hux))) (WShape.le_refl _)
        refine ⟨f₁.join sf hcf, b₁.join sb hcb, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · refine WShapeFun.le_trans ?_ (WShapeFun.join_le_r hcf)
            refine WShapeFun.single_le_iff.2 ?_
            rw [WShapeFun.app_single_ge ((WShape.lift_le_lift hnk).2 hx'le)]
            have hp2_le := TShape.le_trans
              (WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := p1w) (y := p2w) hp_mem) hx'app)) hle_e
            exact (TShape.LE.def hnk hek).1 hp2_le
          · exact WShapeFun.le_trans (hsing₁ q hq') (WShapeFun.join_le_l hcf)
        · exact WShape.HasDom.piEq_join_self hcf hd1₁ (WShape.HasDom.single ((WShape.HasType.lift_iff hnk).2 hx'ty))
        · exact WShape.HasDom.piEq_join_self hcb hd2₁ (WShape.HasDom.single ((WShape.HasType.lift_iff hnk).2 hx'ty))
        · intro x _
          have hsf : PiEqLE (ρ.push x.T) (sf.app x).T F := by
            by_cases hle' : x'k ≤ x
            · rw [WShapeFun.app_single_ge hle']
              exact he'_at.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hle'))
            · rw [WShapeFun.app_single_not_ge hle']; exact .bot (TShape.le_bot.2 rfl)
          have hstep := WShapeFun.app_join_le hcf x
          have hcx := WShapeFun.app_compat hcf x
          have hcxT : (f₁.app x).T.Compat (sf.app x).T :=
            (TShape.Compat.def (Nat.le_refl k) (Nat.le_refl k)).2 (by
              dsimp only [WShape.T]; rw [WShape.lift_self, WShape.lift_self]; exact hcx)
          have hjeq : ((f₁.app x).join (sf.app x) hcx).T ≤ TShape.join (f₁.app x).T (sf.app x).T hcxT := by
            refine (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).2 ?_
            dsimp only [WShape.T]; rw [WShape.lift_self]
            exact WShape.join_lub hcx
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_l hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_r hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
          exact (PiEqLE.join (hi1_any x) hsf).mono (TShape.le_trans (WShape.le_to_T hstep) hjeq)
        · intro x _
          obtain ⟨c₁, hc₁, hfc₁⟩ := hi2_any x
          have hstep := WShapeFun.app_join_le hcb x
          have hcx := WShapeFun.app_compat hcb x
          have hcxT : (b₁.app x).T.Compat (sb.app x).T :=
            (TShape.Compat.def (Nat.le_refl k) (Nat.le_refl k)).2 (by
              dsimp only [WShape.T]; rw [WShape.lift_self, WShape.lift_self]; exact hcx)
          have hjeq : ((b₁.app x).join (sb.app x) hcx).T ≤ TShape.join (b₁.app x).T (sb.app x).T hcxT := by
            refine (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).2 ?_
            dsimp only [WShape.T]; rw [WShape.lift_self]
            exact WShape.join_lub hcx
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_l hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_r hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
          by_cases hle' : x'k ≤ x
          · have hb'_x := hb'_c.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hle'))
            have hcc := PiEqLE.compat hc₁ hb'_x
            refine ⟨TShape.join c₁ b' hcc, PiEqLE.join hc₁ hb'_x, ?_⟩
            refine TShape.le_trans (WShape.le_to_T hstep) (TShape.le_trans hjeq ?_)
            refine TShape.join_lub hcxT
              (TShape.le_trans hfc₁ (eraseS0_mono (TShape.join_le_l hcc))) ?_
            rw [WShapeFun.app_single_ge hle']
            exact TShape.le_trans hbk_le_er (eraseS0_mono (TShape.join_le_r hcc))
          · refine ⟨c₁, hc₁, TShape.le_trans (WShape.le_to_T hstep) (TShape.le_trans hjeq ?_)⟩
            refine TShape.join_lub hcxT hfc₁ ?_
            rw [WShapeFun.app_single_not_ge hle']
            exact TShape.le_trans (TShape.le_bot.2 rfl) (TShape.bot_le _)
        · intro x hx
          have ht1 := hi3₁ x hx
          have ht2 : (sf.app x).HasType (sb.app x) := by
            by_cases hle' : x'k ≤ x
            · rw [WShapeFun.app_single_ge hle', WShapeFun.app_single_ge hle']
              exact (TShape.HasType.def hek hbk).1 heb_er
            · rw [WShapeFun.app_single_not_ge hle', WShapeFun.app_single_not_ge hle']
              exact WShape.HasType.bot_iff.2 (WShape.HasType.bot_iff.2 Shape.HasType.sort_type)
          have hcfx := WShapeFun.app_compat hcf x
          have hcbx := WShapeFun.app_compat hcb x
          have hJ_ty := WShape.HasType.join hcfx hcbx ht1 ht2
          have hf_eqv1 := WShapeFun.app_join_le hcf x
          have hf_eqv2 := WShape.join_lub hcfx (WShapeFun.app_mono_l (WShapeFun.join_le_l hcf) x)
            (WShapeFun.app_mono_l (WShapeFun.join_le_r hcf) x)
          have hb_le := WShape.join_lub hcbx (WShapeFun.app_mono_l (WShapeFun.join_le_l hcb) x)
            (WShapeFun.app_mono_l (WShapeFun.join_le_r hcb) x)
          have hb_ge := WShapeFun.app_join_le hcb x
          have hb_istype : ((b₁.join sb hcb).app x).HasType WShape.type :=
            Shape.HasType.mono_equiv ((b₁.app x).join (sb.app x) hcbx).2 ((b₁.join sb hcb).app x).2
              Shape.WF.sort hb_le hb_ge hJ_ty.isType
          exact Shape.HasType.mono_equiv ((f₁.app x).join (sf.app x) hcfx).2 ((f₁.join sf hcf).app x).2
            ((b₁.join sb hcb).app x).2 hf_eqv2 hf_eqv1
            (WShape.HasType.mono_r hb_le hb_istype hJ_ty)
    obtain ⟨n', hnn', H⟩ := hbuild f.1 (fun _ h => h)
    obtain ⟨f', b, hsing, hd1, hd2, hi1, hi2, hi3⟩ := H n' (Nat.le_refl n')
    have ha' : PiEqLE ρ (a.lift n' hnn').T A := ha.mono (TShape.lift_eqv hnn').2
    have hfl_le : f.lift n' hnn' ≤ f' := by
      refine ShapeFun.LE.iff.2 fun x y hxy => ?_
      obtain ⟨⟨ox, oy⟩, hom, hpair⟩ := List.mem_map.1 hxy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      let oxw : WShape n := ⟨ox, (f.2.2 (ox, oy) hom).1⟩
      have h1' := WShapeFun.single_le_iff.1 (hsing (ox, oy) hom)
      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f'.2.app_spec (oxw.lift n' hnn').2
      exact ⟨x0, y0, hm0, hx0, heq0 ▸ h1'⟩
    let c_fn : WShape n' → TShape := fun x =>
      @dite _ _ (Classical.propDecidable (x.HasType (a.lift n' hnn')))
        (fun hx => Classical.choose (hi2 x hx)) (fun _ => TShape.bot)
    refine ⟨(WShape.lam' f').T, (WShape.forallE (a.lift n' hnn') b).T, ?_,
      .lam ha' hd1 hi1 (TShape.le_refl _),
      .forallE c_fn
        ha' ha' hd2
        (fun x hx => by simp only [c_fn, dite_eq_left hx]; exact (Classical.choose_spec (hi2 x hx)).1)
        (fun x hx => by simp only [c_fn, dite_eq_left hx]; exact (Classical.choose_spec (hi2 x hx)).2)
        (TShape.le_refl _),
      TShape.HasType.T_iff.2 (WShape.HasType.lam'_of_hasTypeLam (WShape.HasTypeLam.of_forall hd1 hd2 hi3))⟩
    refine TShape.le_trans hle (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ hnn')).1 ?_)
    rw [WShape.lift_lam' hnn']
    exact WShape.le_to_T (WShape.lam'_le_lam' hfl_le)

theorem PiEqLE.sound_forallE {ρ : Valuation} {m : TShape} {A B : Expr} {u v : VLevel}
    (H1 : ∀ {a : TShape}, PiEqLE ρ a A →
      ∃ a', a ≤ a' ∧ PiEqLE ρ a' A ∧ a'.HasType (TShape.sort (vlevelNonZero u)))
    (H2 : ∀ {a x : TShape}, PiEqLE ρ a A → x.HasType a →
      ∀ {e : TShape}, PiEqLE (ρ.push x) e B → PiEqInterpTyped (ρ.push x) e B (.sort v))
    (h1 : PiEqLE ρ m (.forallE A B)) :
    PiEqInterpTyped ρ m (.forallE A B) (.sort (.imax u v)) := by
  by_cases hm : m ≤ TShape.bot
  · exact PiEqInterpTyped.bot hm
  cases h1 with
  | bot hb => exact PiEqInterpTyped.bot hb
  | @forallE _ n b₀ b f _ _ _ c₀ hb₀ hb hd hc₀ hfc₀ hle =>
    have hbuild : ∀ (fl : List (Shape n × Shape n)) (hsub : ∀ p ∈ fl, p ∈ f.1),
        ∃ n', ∃ (hnn' : n ≤ n'), ∀ k (hnk : n' ≤ k),
          ∃ f' : WShapeFun k,
            (∀ (p : Shape n × Shape n) (hp : p ∈ fl),
              WShapeFun.single
                (WShape.lift k (⟨p.1, (f.2.2 p (hsub p hp)).1⟩ : WShape n) (Nat.le_trans hnn' hnk))
                (WShape.lift k (⟨p.2, (f.2.2 p (hsub p hp)).2⟩ : WShape n) (Nat.le_trans hnn' hnk)) ≤ f') ∧
            WShape.HasDom f' (b.lift k (Nat.le_trans hnn' hnk)) ∧
            (∀ x : WShape k, x.HasType (b.lift k (Nat.le_trans hnn' hnk)) →
              ∃ c : TShape, PiEqLE (ρ.push x.T) c B ∧ (f'.app x).T ≤ eraseS0 c) ∧
            (∀ x : WShape k, x.HasType (b.lift k (Nat.le_trans hnn' hnk)) →
              (f'.app x).HasType (WShape.sort (vlevelNonZero v))) := by
      intro fl
      induction fl with
      | nil =>
        intro _
        refine ⟨n, Nat.le_refl n, fun k hnk => ?_⟩
        have hbK : (b.lift k hnk).HasType WShape.type := by
          have := (WShape.HasType.lift_iff hnk).2 hd.isType; rwa [WShape.lift_sort] at this
        refine ⟨WShapeFun.bot, fun _ h => absurd h List.not_mem_nil,
          WShape.HasDom.bot hbK,
          fun x _ => ⟨TShape.bot, .bot (TShape.le_refl _), by
            rw [WShapeFun.bot_app]; exact TShape.le_trans (TShape.le_bot.2 rfl) (TShape.bot_le _)⟩,
          fun x _ => by rw [WShapeFun.bot_app]; exact WShape.HasType.bot_iff.2 Shape.HasType.sort_type⟩
      | cons p fl ih =>
        intro hsub
        have hp_mem : p ∈ f.1 := hsub p List.mem_cons_self
        let p1w : WShape n := ⟨p.1, (f.2.2 p hp_mem).1⟩
        let p2w : WShape n := ⟨p.2, (f.2.2 p hp_mem).2⟩
        obtain ⟨k₁, hnk1, H1'⟩ := ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))
        obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd.app_witness p1w
        obtain ⟨c', s', hc_le, hc', hs', hty'⟩ := H2 hb (TShape.HasType.T_iff.2 hx'ty) (hc₀ x' hx'ty)
        have hc'_ty : c'.HasType (TShape.sort (vlevelNonZero v)) :=
          TShape.HasType.mono_r (PiEqLE.sort_le hs') TShape.HasType.sort_type hty'
        let f'x : TShape := eraseS0 c'
        have hf'x_ty : f'x.HasType (TShape.sort (vlevelNonZero v)) := eraseS0_hasType_sort hc'_ty
        have hfx_le_f'x : (f.app x').T ≤ f'x := TShape.le_trans (hfc₀ x' hx'ty) (eraseS0_mono hc_le)
        refine ⟨max k₁ f'x.1, Nat.le_trans hnk1 (Nat.le_max_left _ _), fun k hk => ?_⟩
        have hk1 : k₁ ≤ k := Nat.le_trans (Nat.le_max_left k₁ f'x.1) hk
        have hfk : f'x.1 ≤ k := Nat.le_trans (Nat.le_max_right k₁ f'x.1) hk
        have hnk : n ≤ k := Nat.le_trans hnk1 hk1
        obtain ⟨f₁, hsing₁, hd1₁, hi1₁, hi2₁⟩ := H1' k hk1
        let x'k : WShape k := x'.lift k hnk
        let f'k : WShape k := f'x.2.lift k hfk
        let sf : WShapeFun k := WShapeFun.single x'k f'k
        have hi1_any : ∀ z : WShape k, ∃ c : TShape,
            PiEqLE (ρ.push z.T) c B ∧ (f₁.app z).T ≤ eraseS0 c := by
          intro z
          obtain ⟨z', hz'le, hz'ty, hz'app⟩ := hd1₁.app_witness z
          obtain ⟨c, hc, hfc⟩ := hi1₁ z' hz'ty
          exact ⟨c, hc.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hz'le)),
            TShape.le_trans (WShape.le_to_T hz'app) hfc⟩
        have hc'_at : PiEqLE (ρ.push x'k.T) c' B :=
          hc'.mono_l ((Valuation.LE.refl ρ).push (TShape.lift_eqv hnk).1)
        have hfk_le_er : f'k.T ≤ eraseS0 c' := (TShape.lift_eqv hfk).2
        have hcf : f₁.Compat sf := by
          refine WShapeFun.compat_single_iff.2 fun u v huv hux => ?_
          let z : WShape k := u.join x'k hux
          obtain ⟨c₁, hc₁, hfc₁⟩ := hi1_any z
          have hcc := PiEqLE.compat hc₁
            (hc'_at.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T (WShape.join_le_r hux))))
          have hcT : (f₁.app z).T.Compat f'k.T :=
            hcc.mono (TShape.le_trans hfc₁ (eraseS0_le c₁)) (TShape.le_trans hfk_le_er (eraseS0_le c'))
          have hcW : (f₁.app z).Compat f'k := by
            have := (TShape.Compat.def (Nat.le_refl k) (Nat.le_refl k)).1 hcT
            dsimp only [WShape.T] at this; rwa [WShape.lift_self, WShape.lift_self] at this
          exact hcW.mono (WShape.le_trans (WShapeFun.app_of_mem (x := u) (y := v) huv)
            (f₁.app_mono_r (WShape.join_le_l hux))) (WShape.le_refl _)
        refine ⟨f₁.join sf hcf, ?_, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · refine WShapeFun.le_trans ?_ (WShapeFun.join_le_r hcf)
            refine WShapeFun.single_le_iff.2 ?_
            rw [WShapeFun.app_single_ge ((WShape.lift_le_lift hnk).2 hx'le)]
            have hp2_le := TShape.le_trans
              (WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := p1w) (y := p2w) hp_mem) hx'app))
              hfx_le_f'x
            exact (TShape.LE.def hnk hfk).1 hp2_le
          · exact WShapeFun.le_trans (hsing₁ q hq') (WShapeFun.join_le_l hcf)
        · exact WShape.HasDom.piEq_join_self hcf hd1₁ (WShape.HasDom.single ((WShape.HasType.lift_iff hnk).2 hx'ty))
        · intro x _
          obtain ⟨c₁, hc₁, hfc₁⟩ := hi1_any x
          have hstep := WShapeFun.app_join_le hcf x
          have hcx := WShapeFun.app_compat hcf x
          have hcxT : (f₁.app x).T.Compat (sf.app x).T :=
            (TShape.Compat.def (Nat.le_refl k) (Nat.le_refl k)).2 (by
              dsimp only [WShape.T]; rw [WShape.lift_self, WShape.lift_self]; exact hcx)
          have hjeq : ((f₁.app x).join (sf.app x) hcx).T ≤ TShape.join (f₁.app x).T (sf.app x).T hcxT := by
            refine (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).2 ?_
            dsimp only [WShape.T]; rw [WShape.lift_self]
            exact WShape.join_lub hcx
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_l hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
              (by
                have h := (TShape.LE.def (Nat.le_refl k) (Nat.le_of_eq (Nat.max_self k))).1 (TShape.join_le_r hcxT)
                dsimp only [WShape.T] at h; rwa [WShape.lift_self] at h)
          by_cases hle' : x'k ≤ x
          · have hc'_x := hc'_at.mono_l ((Valuation.LE.refl ρ).push (WShape.le_to_T hle'))
            have hcc := PiEqLE.compat hc₁ hc'_x
            refine ⟨TShape.join c₁ c' hcc, PiEqLE.join hc₁ hc'_x, ?_⟩
            refine TShape.le_trans (WShape.le_to_T hstep) (TShape.le_trans hjeq ?_)
            refine TShape.join_lub hcxT
              (TShape.le_trans hfc₁ (eraseS0_mono (TShape.join_le_l hcc))) ?_
            rw [WShapeFun.app_single_ge hle']
            exact TShape.le_trans hfk_le_er (eraseS0_mono (TShape.join_le_r hcc))
          · refine ⟨c₁, hc₁, TShape.le_trans (WShape.le_to_T hstep) (TShape.le_trans hjeq ?_)⟩
            refine TShape.join_lub hcxT hfc₁ ?_
            rw [WShapeFun.app_single_not_ge hle']
            exact TShape.le_trans (TShape.le_bot.2 rfl) (TShape.bot_le _)
        · intro x hx
          have ht1 := hi2₁ x hx
          have ht2 : (sf.app x).HasType (WShape.sort (vlevelNonZero v)) := by
            by_cases hle' : x'k ≤ x
            · rw [WShapeFun.app_single_ge hle']
              have h := (TShape.HasType.def hfk (Nat.zero_le k)).1 hf'x_ty
              dsimp only [TShape.sort] at h; rwa [WShape.lift_sort] at h
            · rw [WShapeFun.app_single_not_ge hle']
              exact WShape.HasType.bot_iff.2 Shape.HasType.sort_type
          have hcfx := WShapeFun.app_compat hcf x
          have hJ_ty := WShape.HasType.join hcfx (WShape.compat_refl (WShape.sort (vlevelNonZero v))) ht1 ht2
          have hjs : WShape.join (n := k) (WShape.sort (vlevelNonZero v)) (WShape.sort (vlevelNonZero v))
              (WShape.compat_refl _) = WShape.sort (vlevelNonZero v) :=
            Subtype.ext (Shape.join_sort (vlevelNonZero v))
          rw [hjs] at hJ_ty
          have hf_eqv1 := WShapeFun.app_join_le hcf x
          have hf_eqv2 := WShape.join_lub hcfx (WShapeFun.app_mono_l (WShapeFun.join_le_l hcf) x)
            (WShapeFun.app_mono_l (WShapeFun.join_le_r hcf) x)
          exact Shape.HasType.mono_equiv ((f₁.app x).join (sf.app x) hcfx).2 ((f₁.join sf hcf).app x).2
            Shape.WF.sort hf_eqv2 hf_eqv1 hJ_ty
    obtain ⟨n', hnn', H⟩ := hbuild f.1 (fun _ h => h)
    have hcb : b₀.T.Compat b.T := PiEqLE.compat hb₀ hb
    obtain ⟨b'', hbj_le, hb'', hb''_ty⟩ := H1 (PiEqLE.join hb₀ hb)
    let K := max n' b''.1
    have hn'K : n' ≤ K := Nat.le_max_left n' b''.1
    have hb''K : b''.1 ≤ K := Nat.le_max_right n' b''.1
    have hnK : n ≤ K := Nat.le_trans hnn' hn'K
    obtain ⟨f', hsing, hd', hi1', hi2'⟩ := H K hn'K
    let b''K : WShape K := b''.2.lift K hb''K
    have hb_le_b''K : b.lift K hnK ≤ b''K :=
      (TShape.LE.def hnK hb''K).1 (TShape.le_trans (TShape.join_le_r hcb) hbj_le)
    have hb0_le_b''K : b₀.lift K hnK ≤ b''K :=
      (TShape.LE.def hnK hb''K).1 (TShape.le_trans (TShape.join_le_l hcb) hbj_le)
    have hb''K_ty : b''K.HasType WShape.type := by
      have := (TShape.HasType.def hb''K (Nat.zero_le K)).1 hb''_ty.toType
      dsimp only [TShape.type, TShape.sort] at this; rwa [WShape.lift_sort] at this
    have hfl_le : f.lift K hnK ≤ f' := by
      refine ShapeFun.LE.iff.2 fun x y hxy => ?_
      obtain ⟨⟨ox, oy⟩, hom, hpair⟩ := List.mem_map.1 hxy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      let oxw : WShape n := ⟨ox, (f.2.2 (ox, oy) hom).1⟩
      have h1' := WShapeFun.single_le_iff.1 (hsing (ox, oy) hom)
      obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := f'.2.app_spec (oxw.lift K hnK).2
      exact ⟨x0, y0, hm0, hx0, heq0 ▸ h1'⟩
    have hpi_v : WShape.HasTypePi f' b''K (vlevelNonZero v) := by
      have hdom' : WShape.HasDom f' b''K := hd'.mono_r hb_le_b''K hb''K_ty
      have hpi_b : WShape.HasTypePi f' (b.lift K hnK) (vlevelNonZero v) :=
        WShape.HasTypePi.of_forall hd' hi2'
      exact ⟨hdom', hpi_b.2⟩
    have hpi_imax : (WShape.forallE b''K f').HasType (WShape.sort (vlevelNonZero (.imax u v))) := by
      rw [vlevelNonZero_imax]
      exact Shape.HasType.forallE_sort_iff.2 hpi_v
    have hb''K_A : PiEqLE ρ b''K.T A := hb''.mono (TShape.lift_eqv hb''K).2
    have hbK_A : PiEqLE ρ (b.lift K hnK).T A := hb.mono (TShape.lift_eqv hnK).2
    let c_fn : WShape K → TShape := fun x =>
      @dite _ _ (Classical.propDecidable (x.HasType (b.lift K hnK)))
        (fun hx => Classical.choose (hi1' x hx)) (fun _ => TShape.bot)
    refine ⟨(WShape.forallE b''K f').T, TShape.sort (vlevelNonZero (.imax u v)), ?_,
      .forallE c_fn
        hb''K_A hbK_A hd'
        (fun x hx => by simp only [c_fn, dite_eq_left hx]; exact (Classical.choose_spec (hi1' x hx)).1)
        (fun x hx => by simp only [c_fn, dite_eq_left hx]; exact (Classical.choose_spec (hi1' x hx)).2)
        (TShape.le_refl _),
      .sort (TShape.le_refl _), ?_⟩
    · refine TShape.le_trans hle (TShape.le_trans (TShape.lift_eqv (Nat.succ_le_succ hnK)).1 ?_)
      rw [WShape.lift_forallE hnK]
      exact WShape.le_to_T (Bool.and_eq_true_iff.2 ⟨hb0_le_b''K, hfl_le⟩)
    · rw [TShape.HasType.def (Nat.le_refl (K + 1)) (Nat.zero_le (K + 1))]
      dsimp only [WShape.T, TShape.sort]; rw [WShape.lift_self, WShape.lift_sort]
      exact hpi_imax

theorem PiEqLE.piEq_iff {ρ : Valuation} {m : TShape} :
    PiEqLE ρ m (.forallE (.sort .zero) (.const InversionTransfer.constC [])) ↔
    PiEqLE ρ m (.forallE (.sort .zero) (.const constD [])) := by
  constructor
  · intro h
    cases h with
    | bot hb => exact .bot hb
    | forallE c hb hb' hd hc hfc hle =>
      refine .forallE (fun _ => TShape.bot) hb hb' hd (fun _ _ => .bot (TShape.le_refl _)) (fun x hx => ?_) hle
      exact TShape.le_trans (hfc x hx) (TShape.le_trans (eraseS0_of_le_S0 (constC_le (hc x hx))) (TShape.bot_le _))
  · intro h
    cases h with
    | bot hb => exact .bot hb
    | forallE c hb hb' hd hc hfc hle =>
      exact .forallE c hb hb' hd (fun x hx => .bot (constD_le (hc x hx))) hfc hle

/-- Soundness of `PiEqLE` for every derivation in `piEqTheory`. -/
theorem PiEqLE.sound {U : Nat} {Γ : List LocalDecl} {M N A : Expr}
    (h : Derives piEqTheory U .safe Γ M N A) :
    ∀ {ρ : Valuation}, PiEqFits Γ ρ →
      (∀ {m : TShape}, PiEqLE ρ m (stripExpr Γ M) ↔ PiEqLE ρ m (stripExpr Γ N)) ∧
      (∀ {m : TShape}, PiEqLE ρ m (stripExpr Γ M) →
        PiEqInterpTyped ρ m (stripExpr Γ M) (stripExpr Γ A)) := by
  induction h with
  | bvar hv =>
    intro ρ W; exact ⟨fun {_} => Iff.rfl, fun hm => W.bvar hv hm⟩
  | bvarZeta hv =>
    intro ρ W
    rw [stripExpr_bvarZeta hv]
    exact ⟨fun {_} => Iff.rfl, fun hm => by
      rw [← stripExpr_bvarZeta hv] at hm ⊢
      exact W.bvar (LocalValLookup.toTyLookup hv) hm⟩
  | symm _ ih =>
    intro ρ W
    obtain ⟨heq, hty⟩ := ih W
    refine ⟨fun {_} => heq.symm, fun hm => ?_⟩
    obtain ⟨m', a, hm', hm'M, haA, htm⟩ := hty (heq.2 hm)
    exact ⟨m', a, hm', heq.1 hm'M, haA, htm⟩
  | trans _ _ ih1 ih2 =>
    intro ρ W
    obtain ⟨heq1, hty1⟩ := ih1 W
    obtain ⟨heq2, _⟩ := ih2 W
    exact ⟨fun {_} => heq1.trans heq2, hty1⟩
  | @sortDF Γ l₁ l₂ _ _ heq =>
    intro ρ _
    have hnz : vlevelNonZero l₁ = vlevelNonZero l₂ := vlevelNonZero_congr heq
    simp only [stripExpr_sort]
    refine ⟨fun {_} => ⟨fun h => .sort (hnz ▸ PiEqLE.sort_le h),
      fun h => .sort (hnz.symm ▸ PiEqLE.sort_le h)⟩, fun {m} hm => ?_⟩
    refine ⟨TShape.sort (vlevelNonZero l₁), TShape.type, PiEqLE.sort_le hm,
      .sort (TShape.le_refl _), ?_, TShape.HasType.sort_type⟩
    have hsucc : vlevelNonZero (.succ l₁) = true := vlevelNonZero_succ l₁
    exact .sort (by rw [hsucc]; exact TShape.le_refl _)
  | @constDF Γ c ci ls₁ ls₂ hit _ _ _ _ len heq =>
    intro ρ _
    rcases piEqTheory_visible_lookup hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases ls₁ with
      | cons _ _ => cases len
      | nil =>
        cases heq
        rw [stripExpr_const]
        refine ⟨fun {_} => Iff.rfl, fun {m} hm => ?_⟩
        rw [cInfo, ConstInfo.type, Expr.instL, VLevel.inst, stripExpr_sort]
        refine ⟨S0, TShape.type, PiEqLE.constC_le hm, .constC (TShape.le_refl _), ?_, S0_hasType_type⟩
        have hsucc : vlevelNonZero (.succ (VLevel.inst [] .zero)) = true := vlevelNonZero_succ _
        exact .sort (by rw [hsucc]; exact TShape.le_refl _)
    · cases ls₁ with
      | cons _ _ => cases len
      | nil =>
        cases heq
        rw [stripExpr_const]
        exact ⟨fun {_} => Iff.rfl, fun hm => PiEqInterpTyped.bot (PiEqLE.constD_le hm)⟩
  | appDF _ _ ihf iha =>
    intro ρ W
    obtain ⟨hf_eq, hf_ty⟩ := ihf W
    obtain ⟨ha_eq, _⟩ := iha W
    rw [stripExpr_app, stripExpr_app, stripExpr_inst_cdecl _ _ _ _]
    refine ⟨fun {m} => ⟨fun hm => ?_, fun hm => ?_⟩, fun hm => ?_⟩
    · cases hm with
      | bot hb => exact .bot hb
      | app hf ha hle => exact .app (hf_eq.1 hf) (ha_eq.1 ha) hle
    · cases hm with
      | bot hb => exact .bot hb
      | app hf ha hle => exact .app (hf_eq.2 hf) (ha_eq.2 ha) hle
    · exact PiEqLE.sound_app (fun {m'} hm' => by simpa [stripExpr_forallE] using hf_ty hm') hm
  | lamDF _ _ ihA ihb =>
    intro ρ W
    obtain ⟨hA_eq, _⟩ := ihA W
    rw [stripExpr_lam, stripExpr_lam, stripExpr_forallE]
    refine ⟨fun {m} => ⟨fun hm => ?_, fun hm => ?_⟩, fun hm => ?_⟩
    · cases hm with
      | bot hb => exact .bot hb
      | lam ha hd hbody hle =>
        exact .lam (hA_eq.1 ha) hd
          (fun x hx => (ihb (W.cdecl ha (TShape.HasType.T_iff.2 hx))).1.1 (hbody x hx)) hle
    · cases hm with
      | bot hb => exact .bot hb
      | lam ha hd hbody hle =>
        exact .lam (hA_eq.2 ha) hd
          (fun x hx => (ihb (W.cdecl (hA_eq.2 ha) (TShape.HasType.T_iff.2 hx))).1.2 (hbody x hx)) hle
    · exact PiEqLE.sound_lam (fun ha hx => (ihb (W.cdecl ha hx)).2) hm
  | forallEDF _ _ ihA ihB =>
    intro ρ W
    obtain ⟨hA_eq, hA_ty⟩ := ihA W
    rw [stripExpr_forallE, stripExpr_forallE, stripExpr_sort]
    refine ⟨fun {m} => ⟨fun hm => ?_, fun hm => ?_⟩, fun hm => ?_⟩
    · cases hm with
      | bot hb => exact .bot hb
      | forallE c hb hb' hd hc hfc hle =>
        exact .forallE c (hA_eq.1 hb) (hA_eq.1 hb') hd
          (fun x hx => (ihB (W.cdecl hb' (TShape.HasType.T_iff.2 hx))).1.1 (hc x hx)) hfc hle
    · cases hm with
      | bot hb => exact .bot hb
      | forallE c hb hb' hd hc hfc hle =>
        exact .forallE c (hA_eq.2 hb) (hA_eq.2 hb') hd
          (fun x hx => (ihB (W.cdecl (hA_eq.2 hb') (TShape.HasType.T_iff.2 hx))).1.2 (hc x hx)) hfc hle
    · exact PiEqLE.sound_forallE
        (fun {a} ha => PiEqInterpTyped.hsort' (fun {x} hx => by simpa [stripExpr_sort] using hA_ty hx) ha)
        (fun {a x} ha hx {e} he => by simpa [stripExpr_sort] using (ihB (W.cdecl ha hx)).2 he) hm
  | defeqDF _ _ ihAB ihxy =>
    intro ρ W
    obtain ⟨hAB_eq, _⟩ := ihAB W
    obtain ⟨hxy_eq, hxy_ty⟩ := ihxy W
    refine ⟨hxy_eq, fun hm => ?_⟩
    obtain ⟨m', a, hm', hm'x, haA, htm⟩ := hxy_ty hm
    exact ⟨m', a, hm', hm'x, hAB_eq.1 haA, htm⟩
  | beta _ _ ihb iha =>
    intro ρ W
    obtain ⟨_, ha_ty⟩ := iha W
    rw [stripExpr_app, stripExpr_lam, stripExpr_inst_cdecl _ _ _ _, stripExpr_inst_cdecl _ _ _ _]
    refine ⟨fun {m} => ⟨PiEqLE.app_lam_le, fun hm => ?_⟩, fun hm => ?_⟩
    · obtain ⟨x, hb_m, hx_a⟩ := PiEqLE.inst_iff.1 hm
      obtain ⟨x', a_ty, hxx', hx'a, haA, htx'⟩ := ha_ty hx_a
      let k := max (max x'.1 a_ty.1) m.1
      have hx'k : x'.1 ≤ k := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      have ha_k : a_ty.1 ≤ k := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      have hmk : m.1 ≤ k := Nat.le_max_right _ _
      let x'W : WShape k := x'.2.lift k hx'k
      let aW : WShape k := a_ty.2.lift k ha_k
      let mW : WShape k := m.2.lift k hmk
      let f : WShapeFun k := WShapeFun.single x'W mW
      have htx'W : x'W.HasType aW := (TShape.HasType.def hx'k ha_k).1 htx'
      have hm_le : m ≤ TShape.app (WShape.lam' f).T x' :=
        TShape.le_trans (TShape.lift_eqv hmk).1
          (TShape.le_trans TShape.le_app_lam'_single (TShape.app_mono (TShape.le_refl _) (TShape.lift_eqv hx'k).2))
      refine .app (.lam (haA.mono (TShape.lift_eqv ha_k).2) (WShape.HasDom.single htx'W) (fun z _ => ?_) (TShape.le_refl _)) hx'a hm_le
      by_cases hxz : x'W ≤ z
      · rw [WShapeFun.app_single_ge hxz]
        have hle_z := TShape.le_trans hxx' (TShape.le_trans (TShape.lift_eqv hx'k).1 (WShape.le_to_T hxz))
        exact (hb_m.mono (TShape.lift_eqv hmk).2).mono_l ((Valuation.LE.refl ρ).push hle_z)
      · rw [WShapeFun.app_single_not_ge hxz]; exact .bot (TShape.le_bot.2 rfl)
    · exact PiEqLE.sound_app (PiEqLE.sound_lam (fun ha hx => (ihb (W.cdecl ha hx)).2)) hm
  | @eta Γ A B f _ ihf =>
    intro ρ W
    obtain ⟨_, hf_ty⟩ := ihf W
    rw [stripExpr_lam, stripExpr_app, stripExpr_lift_cdecl, stripExpr_bvar_zero_cdecl]
    have heq : ∀ {m : TShape},
        PiEqLE ρ m (.lam (stripExpr Γ A) (.app (stripExpr Γ f).lift (.bvar 0))) ↔
        PiEqLE ρ m (stripExpr Γ f) := by
      intro m
      constructor
      · intro hm
        cases hm with
        | bot hb => exact .bot hb
        | @lam _ n a g _ _ _ ha hd hbody hle =>
          have hpair : ∀ (p : Shape n × Shape n) (hp : p ∈ g.1),
              ∃ fp : TShape, PiEqLE ρ fp (stripExpr Γ f) ∧
                (WShape.T ⟨p.2, (g.2.2 p hp).2⟩) ≤ TShape.app fp (WShape.T ⟨p.1, (g.2.2 p hp).1⟩) := by
            intro p hp
            let p1w : WShape n := ⟨p.1, (g.2.2 p hp).1⟩
            let p2w : WShape n := ⟨p.2, (g.2.2 p hp).2⟩
            obtain ⟨x', hx'le, hx'ty, hx'app⟩ := hd.app_witness p1w
            have hgx' := hbody x' hx'ty
            have hp2_gx' := WShape.le_to_T (WShape.le_trans (WShapeFun.app_of_mem (x := p1w) (y := p2w) hp) hx'app)
            cases hgx' with
            | bot hb =>
              exact ⟨TShape.bot, .bot (TShape.le_refl _),
                TShape.le_trans hp2_gx' (TShape.le_trans hb (TShape.bot_le _))⟩
            | app hfp ha0 hle0 =>
              have hfp' := PiEqLE.weak_iff.1 hfp
              have ha0_le := TShape.le_trans (PiEqLE.bvar_iff.1 ha0) (WShape.le_to_T hx'le)
              exact ⟨_, hfp', TShape.le_trans hp2_gx'
                (TShape.le_trans hle0 (TShape.app_mono (TShape.le_refl _) ha0_le))⟩
          have hfold : ∀ (fl : List (Shape n × Shape n)) (hsub : ∀ p ∈ fl, p ∈ g.1),
              ∃ fJ : TShape, PiEqLE ρ fJ (stripExpr Γ f) ∧
                ∀ (p : Shape n × Shape n) (hp : p ∈ fl),
                  (WShape.T ⟨p.2, (g.2.2 p (hsub p hp)).2⟩) ≤
                    TShape.app fJ (WShape.T ⟨p.1, (g.2.2 p (hsub p hp)).1⟩) := by
            intro fl
            induction fl with
            | nil => intro _; exact ⟨TShape.bot, .bot (TShape.le_refl _), fun _ h => absurd h List.not_mem_nil⟩
            | cons p fl ih =>
              intro hsub
              obtain ⟨fp, hfp, hp_le⟩ := hpair p (hsub p List.mem_cons_self)
              obtain ⟨fr, hfr, hr_le⟩ := ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))
              have hc := PiEqLE.compat hfp hfr
              refine ⟨TShape.join fp fr hc, PiEqLE.join hfp hfr, fun q hq => ?_⟩
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact TShape.le_trans hp_le (TShape.app_mono (TShape.join_le_l hc) (TShape.le_refl _))
              · exact TShape.le_trans (hr_le q hq') (TShape.app_mono (TShape.join_le_r hc) (TShape.le_refl _))
          obtain ⟨fJ, hfJ, hall⟩ := hfold g.1 (fun _ h => h)
          obtain ⟨f', s', hfJ_le, hf', hs', htf'⟩ := hf_ty hfJ
          by_cases hf'_bot : f' ≤ TShape.bot
          · have hnotnz : ¬ ShapeFun.NonZero g.1 := by
              rintro ⟨p, hp, hne⟩
              have h1 := TShape.le_trans (hall p hp)
                (TShape.app_mono (TShape.le_trans hfJ_le hf'_bot) (TShape.le_refl _))
              rw [TShape.app_bot_l] at h1
              exact hne (Shape.le_bot.2 (congrArg Subtype.val (TShape.le_bot.1 h1)))
            refine .bot (TShape.le_trans hle ?_)
            unfold WShape.lam'; simp [hnotnz]; exact TShape.le_bot.2 rfl
          · have hs'_nbot : ¬ s' ≤ TShape.bot := fun hb => hf'_bot (htf'.bot_r hb)
            rw [stripExpr_forallE] at hs'
            cases hs' with
            | bot hb => exact absurd hb hs'_nbot
            | forallE _ _ _ _ _ _ hsle =>
              rcases TShape.le_forallE_inv hsle with hsb | ⟨n_s, b_s, f_s, rfl, _, _⟩
              · exact absurd hsb hs'_nbot
              · rcases TShape.HasType.forallE_inv htf' with hfb | ⟨n_g, g', hnz', rfl, _⟩
                · exact absurd hfb hf'_bot
                · let K := max n n_g
                  have hnK : n ≤ K := Nat.le_max_left n n_g
                  have hngK : n_g ≤ K := Nat.le_max_right n n_g
                  have hg_le : g.lift K hnK ≤ g'.lift K hngK := by
                    refine ShapeFun.LE.iff.2 fun x y hxy => ?_
                    obtain ⟨⟨ox, oy⟩, hom, hpair'⟩ := List.mem_map.1 hxy
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair'
                    let oxw : WShape n := ⟨ox, (g.2.2 (ox, oy) hom).1⟩
                    let oyw : WShape n := ⟨oy, (g.2.2 (ox, oy) hom).2⟩
                    have hoy_app : oyw.T ≤ ((g'.lift K hngK).app (oxw.lift K hnK)).T := by
                      have h1 := TShape.le_trans (hall (ox, oy) hom) (TShape.app_mono hfJ_le (TShape.le_refl _))
                      have hgl := TShape.lift_eqv (x := WShape.lam g' hnz') (Nat.succ_le_succ hngK)
                      have heqv := TShape.app_lam_eqv (g'.lift K hngK)
                        ((WShapeFun.nonZero_lift_iff hngK).2 hnz') (oxw.lift K hnK)
                      exact TShape.le_trans h1
                        (TShape.le_trans (TShape.app_mono hgl.1 (TShape.lift_eqv hnK).1) heqv.1)
                    have hoy_w : oyw.lift K hnK ≤ (g'.lift K hngK).app (oxw.lift K hnK) := by
                      have := (TShape.LE.def hnK (Nat.le_refl K)).1 hoy_app
                      dsimp only [WShape.T] at this; rwa [WShape.lift_self] at this
                    obtain ⟨x0, y0, hm0, hx0, heq0, _⟩ := (g'.lift K hngK).2.app_spec (oxw.lift K hnK).2
                    exact ⟨x0, y0, hm0, hx0, heq0 ▸ hoy_w⟩
                  have hlam_le : (WShape.lam' g).T ≤ (WShape.lam g' hnz').T := by
                    have h1 : (WShape.lam' g).T ≤ (WShape.lam' (g.lift K hnK)).T := by
                      rw [← WShape.lift_lam' hnK]; exact (TShape.lift_eqv (Nat.succ_le_succ hnK)).1
                    have h2 : (WShape.lam' (g.lift K hnK)).T ≤ (WShape.lam' (g'.lift K hngK)).T :=
                      WShape.le_to_T (WShape.lam'_le_lam' hg_le)
                    have h3 : (WShape.lam' (g'.lift K hngK)).T ≤ (WShape.lam g' hnz').T := by
                      have hnzK := (WShapeFun.nonZero_lift_iff hngK).2 hnz'
                      unfold WShape.lam'; simp only [hnzK, dite_true]
                      exact (TShape.lift_eqv (x := WShape.lam g' hnz') (Nat.succ_le_succ hngK)).2
                    exact TShape.le_trans h1 (TShape.le_trans h2 h3)
                  exact hf'.mono (TShape.le_trans hle hlam_le)
      · intro hm
        obtain ⟨f', s', hmf', hf', hs', htf'⟩ := hf_ty hm
        by_cases hf'_bot : f' ≤ TShape.bot
        · exact .bot (TShape.le_trans hmf' hf'_bot)
        · have hs'_nbot : ¬ s' ≤ TShape.bot := fun hb => hf'_bot (htf'.bot_r hb)
          rw [stripExpr_forallE] at hs'
          cases hs' with
          | bot hb => exact absurd hb hs'_nbot
          | @forallE _ n_pi b_pi b_pi' f_pi _ _ _ c_pi hb_pi hb_pi' hd_pi hc_pi hfc_pi hsle =>
            rcases TShape.le_forallE_inv hsle with hsb | ⟨n_s, b_s, f_s, rfl, _, _⟩
            · exact absurd hsb hs'_nbot
            · rcases TShape.HasType.forallE_inv htf' with hfb | ⟨n_g, g, hnz, rfl, hlam⟩
              · exact absurd hfb hf'_bot
              · let K := max n_g n_s
                have hng : n_g ≤ K := Nat.le_max_left n_g n_s
                have hns : n_s ≤ K := Nat.le_max_right n_g n_s
                have hs_orig : PiEqLE ρ (WShape.forallE b_s f_s).T
                    (.forallE (stripExpr Γ A) (stripExpr (.cdecl A :: Γ) B)) :=
                  .forallE c_pi hb_pi hb_pi' hd_pi hc_pi hfc_pi hsle
                have hb_A : PiEqLE ρ (b_s.lift K hns).T (stripExpr Γ A) :=
                  hs_orig.forallE_inv.1.mono (TShape.lift_eqv hns).2
                have hm_le : m ≤ (WShape.lam' (g.lift K hng)).T := by
                  have hnzK := (WShapeFun.nonZero_lift_iff hng).2 hnz
                  unfold WShape.lam'; simp only [hnzK, dite_true]
                  exact TShape.le_trans hmf' (TShape.lift_eqv (x := WShape.lam g hnz) (Nat.succ_le_succ hng)).1
                refine .lam hb_A hlam.2.1 (fun x _ => ?_) hm_le
                have happ_le : ((g.lift K hng).app x).T ≤ TShape.app (WShape.lam g hnz).T x.T := by
                  have heqv := TShape.app_lam_eqv (g.lift K hng) ((WShapeFun.nonZero_lift_iff hng).2 hnz) x
                  have hgl := TShape.lift_eqv (x := WShape.lam g hnz) (Nat.succ_le_succ hng)
                  exact TShape.le_trans heqv.2 (TShape.app_mono hgl.2 (TShape.le_refl _))
                exact .app hf'.weak (.bvar (TShape.le_refl x.T)) happ_le
    refine ⟨heq, fun hm => ?_⟩
    obtain ⟨m', a, hm', hm'f, ha, htm⟩ := hf_ty (heq.1 hm)
    exact ⟨m', a, hm', heq.2 hm'f, ha, htm⟩
  | @proofIrrel Γ P p q _ _ _ ihP ihp ihq =>
    intro ρ W
    obtain ⟨_, hP_ty⟩ := ihP W
    obtain ⟨_, hp_ty⟩ := ihp W
    obtain ⟨_, hq_ty⟩ := ihq W
    have toBot : ∀ {M : Expr},
        (∀ {m}, PiEqLE ρ m M → PiEqInterpTyped ρ m M (stripExpr Γ P)) →
        ∀ {m}, PiEqLE ρ m M → m ≤ TShape.bot := by
      intro M hM m hm
      obtain ⟨m', a, hmm', _, haP, htm'⟩ := hM hm
      obtain ⟨a', s, haa', _, hs0, hta'⟩ := hP_ty haP
      rw [stripExpr_sort] at hs0
      have ha'_prop : a'.HasType (TShape.sort false) := by
        have hle := PiEqLE.sort_le hs0; rw [vlevelNonZero_zero] at hle
        exact TShape.HasType.mono_r hle TShape.HasType.sort_type hta'
      have hm'_a' : m'.HasType a' := TShape.HasType.mono_r haa' ha'_prop.toType htm'
      exact TShape.le_trans hmm' (ha'_prop.proofIrrel hm'_a')
    exact ⟨fun {_} => ⟨fun h => .bot (toBot hp_ty h), fun h => .bot (toBot hq_ty h)⟩,
      fun h => PiEqInterpTyped.bot (toBot hp_ty h)⟩
  | delta hit _ hval =>
    rcases piEqTheory_visible_lookup hit with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hval
  | @extra Γ df ls law _ _ _ _ _ len =>
    intro ρ _
    obtain rfl := piEqTheory_equations_iff.1 law
    cases ls with
    | cons _ _ => cases len
    | nil =>
      have hL : stripExpr Γ (piEq.lhs.instL []) = .forallE (.sort .zero) (.const InversionTransfer.constC []) := by
        simp [piEq, Expr.instL, VLevel.inst, stripExpr_forallE, stripExpr_sort, stripExpr_const]
      have hR : stripExpr Γ (piEq.rhs.instL []) = .forallE (.sort .zero) (.const constD []) := by
        simp [piEq, Expr.instL, VLevel.inst, stripExpr_forallE, stripExpr_sort, stripExpr_const]
      have hT : stripExpr Γ (piEq.type.instL []) = .sort (.succ .zero) := by
        simp [piEq, Expr.instL, VLevel.inst, stripExpr_sort]
      rw [hL, hR, hT]
      refine ⟨fun {_} => PiEqLE.piEq_iff, fun {m} hm => ?_⟩
      have hpi_ty : PiEqInterpTyped ρ m (.forallE (.sort .zero) (.const InversionTransfer.constC []))
          (.sort (.imax (.succ .zero) (.succ .zero))) := by
        refine PiEqLE.sound_forallE (u := .succ .zero) (v := .succ .zero) ?_ ?_ hm
        · intro a ha
          refine ⟨TShape.sort false, ?_, .sort (by rw [vlevelNonZero_zero]; exact TShape.le_refl _), ?_⟩
          · have := PiEqLE.sort_le ha; rwa [vlevelNonZero_zero] at this
          · rw [vlevelNonZero_succ]; exact TShape.HasType.sort_type
        · intro _ _ _ _ e he
          refine ⟨S0, TShape.type, PiEqLE.constC_le he, .constC (TShape.le_refl _),
            .sort (by rw [vlevelNonZero_succ]; exact TShape.le_refl _), S0_hasType_type⟩
      obtain ⟨m', s, hmm', hm'L, hs, htm'⟩ := hpi_ty
      have hs' : PiEqLE ρ s (.sort (.succ .zero)) := by
        have hle := PiEqLE.sort_le hs
        rw [vlevelNonZero_imax] at hle
        exact .sort hle
      exact ⟨m', s, hmm', hm'L, hs', htm'⟩
  | @letDF Γ A A' _ v v' b b' B _ _ _ _ ihv ihb =>
    intro ρ W
    obtain ⟨hv_eq, hv_ty⟩ := ihv W
    obtain ⟨hb_eq, hb_ty⟩ := ihb (W.ldecl hv_ty)
    rw [stripExpr_letE, stripExpr_letE, ← stripExpr_inst_ldecl Γ A v B]
    refine ⟨fun {m} => ?_, hb_ty⟩
    refine hb_eq.trans ?_
    rw [stripExpr_inst_ldecl Γ A v b', stripExpr_inst_ldecl Γ A' v' b',
      stripExpr_inst_cdecl Γ A b' v, stripExpr_inst_cdecl Γ A b' v']
    simp only [PiEqLE.inst_iff]
    exact ⟨fun ⟨a, h1, h2⟩ => ⟨a, h1, hv_eq.1 h2⟩, fun ⟨a, h1, h2⟩ => ⟨a, h1, hv_eq.2 h2⟩⟩
  | zeta _ _ ihv ihb =>
    intro ρ W
    obtain ⟨_, hv_ty⟩ := ihv W
    obtain ⟨_, hb_ty⟩ := ihb (W.ldecl hv_ty)
    rw [stripExpr_letE, ← stripExpr_inst_ldecl _ _ _ _, ← stripExpr_inst_ldecl _ _ _ _]
    exact ⟨fun {_} => Iff.rfl, hb_ty⟩
  | natLitDF hit =>
    rcases piEqTheory_visible_lookup hit with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 natName_ne_constC
    · exact absurd h1 natName_ne_constD
  | strLitDF rev => cases rev
  | projDF grant => exact absurd grant piEqTheory_no_proj
  | projBeta grant => exact absurd grant piEqTheory_no_proj
  | structEta grant => exact absurd grant piEqTheory_no_eta
  | @unique Γ A x y _ _ _ _ ihx ihy ihg =>
    intro ρ W
    obtain ⟨_, hx_ty⟩ := ihx W
    obtain ⟨_, hy_ty⟩ := ihy W
    have toBot : ∀ {M : Expr},
        (∀ {m}, PiEqLE ρ m M → PiEqInterpTyped ρ m M (stripExpr Γ A)) →
        ∀ {m}, PiEqLE ρ m M → m ≤ TShape.bot := by
      intro M hM m hm
      obtain ⟨m', a, hmm', _, haA, htm'⟩ := hM hm
      have W1 : PiEqFits (.cdecl A :: Γ) (ρ.push m') := W.cdecl haA htm'
      have haA1 : PiEqLE (ρ.push m') a (stripExpr (.cdecl A :: Γ) A.lift) := by
        rw [stripExpr_lift_cdecl]; exact haA.weak
      have W2 : PiEqFits (GenericPair.context Γ A) ((ρ.push m').push TShape.bot) :=
        W1.cdecl haA1 (TShape.HasType.bot_iff.2 htm'.isType)
      have hb1 : PiEqLE ((ρ.push m').push TShape.bot) m'
          (stripExpr (GenericPair.context Γ A) (.bvar 1)) := by
        dsimp only [GenericPair.context]
        rw [stripExpr_bvar_succ_cdecl, stripExpr_bvar_zero_cdecl]
        exact .bvar (TShape.le_refl m')
      have hb0 := (ihg W2).1.1 hb1
      dsimp only [GenericPair.context] at hb0
      rw [stripExpr_bvar_zero_cdecl] at hb0
      exact TShape.le_trans hmm' (PiEqLE.bvar_iff.1 hb0)
    exact ⟨fun {_} => ⟨fun h => .bot (toBot hx_ty h), fun h => .bot (toBot hy_ty h)⟩,
      fun h => PiEqInterpTyped.bot (toBot hx_ty h)⟩

/-- `piEqTheory` derives the dependent-product conversion `(∀ _ : Prop, c) ≡ (∀ _ : Prop, d)`. -/
public theorem piEqTheory_pi_path :
    TypePath piEqTheory 0 .safe []
      (.forallE (.sort .zero) (.const constC []))
      (.forallE (.sort .zero) (.const constD [])) := by
  have h := Derives.extra (t := piEqTheory) (U := 0) (safety := .safe) (Γ := []) (df := piEq) (ls := [])
    (piEqTheory_equations_iff.2 rfl) (by decide)
    ⟨trivial, fun _ h => nomatch h⟩ ⟨trivial, fun _ h => nomatch h⟩ trivial
    (fun _ h => nomatch h) rfl
  exact TypePath.one (by simpa [piEq, Expr.instL, VLevel.inst] using h)

/-- `piEqTheory` fails product inversion: `∀ _ : Prop, c` converts to `∀ _ : Prop, d`,
yet `c` does NOT convert to `d` under `[.cdecl (.sort .zero)]`. -/
public theorem piEqTheory_not_forallE_inv :
    ¬ TypePath piEqTheory 0 .safe [.cdecl (.sort .zero)] (.const constC []) (.const constD []) := by
  intro p
  have W : PiEqFits [.cdecl (.sort .zero)] (Valuation.nil.push TShape.bot) :=
    PiEqFits.cdecl .nil (.sort (TShape.le_refl _))
      (TShape.HasType.bot_iff.2 TShape.HasType.sort_type)
  have hiff : ∀ {A B : Expr}, TypePath piEqTheory 0 .safe [.cdecl (.sort .zero)] A B →
      ∀ {m}, PiEqLE (Valuation.nil.push TShape.bot) m (stripExpr [.cdecl (.sort .zero)] A) ↔
        PiEqLE (Valuation.nil.push TShape.bot) m (stripExpr [.cdecl (.sort .zero)] B) := by
    intro A B q
    induction q with
    | same => intro _; exact Iff.rfl
    | next _ step ih => intro m; exact ih.trans (PiEqLE.sound step W).1
  have hC : PiEqLE (Valuation.nil.push TShape.bot) S0
      (stripExpr [.cdecl (.sort .zero)] (.const constC [])) := by
    rw [stripExpr_const]; exact .constC (TShape.le_refl _)
  have hD := (hiff p).1 hC
  rw [stripExpr_const] at hD
  exact S0_not_le_bot (PiEqLE.constD_le hD)

end Mettapedia.Languages.Lean.Spec.InversionTransfer
