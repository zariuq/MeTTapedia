module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ConstructorSystemDevelopment
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeEliminatorSpines

/-!
# When family-only specialization preserves the submitted eliminator

Submitting a motive in long form is different from replacing an arbitrary
submission by its expansion. This comparison concerns conversion in the
native calculus, not the soundness of any specific typed elaborator.
Expansion depths compose by maximum up to conversion, but their raw
node counts add. An inspector of syntax can distinguish the two.
The arity comparison uses the untyped conversion relation on scoped terms;
its witnesses are not claimed to be well-typed at arbitrary arities.
-/

@[expose] public section
set_option autoImplicit false

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId

namespace Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeEliminatorSpines

open Presentation NativeRelatorConversionCompletion
open FormationSensitiveBasedIdentity (doubleWeaken motiveBody)

variable {n m : ℕ}

/-- Exactly the image, up to conversion, of k-fold abstraction. -/
def Reconstructible (k : ℕ) (p : Tower.Tm n) : Prop :=
  ∃ b : Tower.Tm (n + k), AuthoredConv p (lamK k b)

theorem family_congr (k : ℕ) {p q : Tower.Tm n} (h : AuthoredConv p q) :
    AuthoredConv (familyK k p) (familyK k q) := by
  induction k with
  | zero => exact h
  | succ k ih => exact Conv.congApp (Conv.renameTerms wk ih) (.refl _)

theorem abstract_congr (k : ℕ) {b c : Tower.Tm (n + k)} (h : AuthoredConv b c) :
    AuthoredConv (lamK k b) (lamK k c) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (Conv.congLam h)

theorem reconstructible_iff (k : ℕ) (p : Tower.Tm n) :
    Reconstructible k p ↔ AuthoredConv p (lamK k (familyK k p)) := by
  refine ⟨?_, fun h => ⟨_,h⟩⟩
  rintro ⟨b,h⟩
  have opens : AuthoredConv (familyK k p) b :=
    .trans _ _ _ (family_congr k h) (familyK_lamK k b)
  exact .trans _ _ _ h (abstract_congr k (.symm _ _ opens))

theorem Reconstructible.fewer {p : Tower.Tm n} {k : ℕ} (h : Reconstructible (k+1) p) :
    Reconstructible k p := by
  obtain ⟨b,hb⟩ := h
  exact ⟨.lam b,hb⟩

/-- Reindex both sides of the section--retraction pair by the same
substitution lifted under the k fresh variables. -/
theorem reindex_family (σ : Presentation.Sub Tower.Head n m) (k : ℕ) :
    ∃ ρ : Presentation.Sub Tower.Head (n+k) (m+k),
      (∀ b, subst σ (lamK k b) = lamK k (subst ρ b)) ∧
      ∀ p, subst ρ (familyK k p) = familyK k (subst σ p) := by
  induction k with
  | zero => exact ⟨σ, fun _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨ρ,abs,app⟩ := ih
    refine ⟨liftSub ρ, fun b => abs (.lam b), fun p => ?_⟩
    simp only [familyK, subst, liftSub_zero, subst_liftSub_wk, app]

theorem Reconstructible.substitute {p : Tower.Tm n} {k : ℕ} (h : Reconstructible k p)
    (σ : Presentation.Sub Tower.Head n m) : Reconstructible k (subst σ p) := by
  obtain ⟨ρ,eq,_⟩ := reindex_family σ k
  obtain ⟨b,hb⟩ := h
  refine ⟨subst ρ b, ?_⟩
  rw [← eq]
  exact Conv.substitute σ hb

theorem recovered_family_iff (k : ℕ) {p q : Tower.Tm n}
    (hp : Reconstructible k p) (hq : Reconstructible k q) :
    AuthoredConv (familyK k p) (familyK k q) ↔ AuthoredConv p q :=
  ⟨fun h => .trans _ _ _ ((reconstructible_iff _ _).mp hp)
    (.trans _ _ _ (abstract_congr k h) (.symm _ _ ((reconstructible_iff _ _).mp hq))),
    family_congr k⟩

/-- Re-abstract a family once, in its original context. -/
def expandAt (k : ℕ) (p : Tower.Tm n) : Tower.Tm n := lamK k (familyK k p)

theorem Reconstructible.mono {i j : ℕ} (le : i ≤ j) {p : Tower.Tm n}
    (h : Reconstructible j p) : Reconstructible i p := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih h.fewer

theorem family_mono {i j : ℕ} (le : i ≤ j) {p q : Tower.Tm n}
    (h : AuthoredConv (familyK i p) (familyK i q)) :
    AuthoredConv (familyK j p) (familyK j q) := by
  induction le with
  | refl => exact h
  | step _ ih => exact Conv.congApp (Conv.renameTerms wk ih) (.refl _)

/-- Repeating expansions in any order amounts, up to native conversion,
to retaining just the greatest arity. No eta rule is used. -/
theorem expandAt_comp (i j : ℕ) (p : Tower.Tm n) :
    AuthoredConv (expandAt i (expandAt j p)) (expandAt (max i j) p) := by
  rcases Nat.le_total i j with le | le
  · rw [max_eq_right le]
    have long : Reconstructible j (expandAt j p) := ⟨_, .refl _⟩
    exact .symm _ _ ((reconstructible_iff _ _).mp (long.mono le))
  · rw [max_eq_left le]
    exact abstract_congr i (family_mono le (familyK_lamK j (familyK j p)))

theorem expandAt_substitute (σ : Presentation.Sub Tower.Head n m) (k : ℕ) (p : Tower.Tm n) :
    subst σ (expandAt k p) = expandAt k (subst σ p) := by
  obtain ⟨ρ,abs,app⟩ := reindex_family σ k
  rw [expandAt, abs, app, expandAt]

/-- Each extra argument strictly coarsens the observation. At depth k
the first term still opens to a variable; the second opens to a lambda.
At k+1 they are convertible. One ambient variable suffices at every k. -/
theorem strict_arity (k : ℕ) :
    ∃ p q : Tower.Tm 1, Reconstructible k p ∧ ¬ Reconstructible (k+1) p ∧
      Reconstructible (k+1) q ∧
      ¬ AuthoredConv (familyK k p) (familyK k q) ∧
      AuthoredConv (familyK (k+1) p) (familyK (k+1) q) := by
  let i : Fin (1 + k) := ⟨0, by omega⟩
  let p : Tower.Tm 1 := lamK k (.var i)
  have short : ¬ Reconstructible (k+1) p := by
    rintro ⟨b,h⟩
    exact var_not_conv_lam i b (.trans _ _ _ (.symm _ _ (familyK_lamK k (.var i)))
      (.trans _ _ _ (family_congr k h) (familyK_lamK k (.lam b))))
  let q : Tower.Tm 1 := lamK (k+1) (familyK (k+1) p)
  refine ⟨p,q,⟨_,.refl _⟩,short,⟨_,.refl _⟩,?_,.symm _ _ (familyK_lamK (k+1) _)⟩
  intro same
  have longQ : Reconstructible (k+1) q := ⟨_, .refl _⟩
  have pq : AuthoredConv p q := (recovered_family_iff k ⟨_,.refl _⟩ longQ.fewer).mp same
  exact short ⟨_,pq⟩

/-- Repeated expansion in an adapter chain, before contracting any redexes. -/
def chain (depths : List ℕ) (p : Tower.Tm n) := depths.foldr expandAt p

theorem chain_fuses (depths : List ℕ) (p : Tower.Tm n) :
    AuthoredConv (chain depths p) (expandAt (depths.foldr max 0) p) := by
  induction depths with
  | nil => exact .refl _
  | cons i rest ih =>
    exact .trans _ _ _ (abstract_congr i (family_congr i ih))
      (expandAt_comp i (rest.foldr max 0) p)

open ConstructorSystem (nodeCount nodeCount_rename)

private theorem family_nodes (k : ℕ) (p : Tower.Tm n) :
    nodeCount (familyK k p) = nodeCount p + 2*k := by
  induction k with
  | zero => simp [familyK]
  | succ k ih =>
    rw [familyK, nodeCount, nodeCount_rename, ih, nodeCount]
    omega

private theorem abstraction_nodes (k : ℕ) (body : Tower.Tm (n+k)) :
    nodeCount (lamK k body) = nodeCount body + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [lamK, ih, nodeCount]
    omega

/-- Count raw term constructors, not machine instructions or shared DAG nodes. -/
theorem expansion_nodes (k : ℕ) (p : Tower.Tm n) :
    nodeCount (expandAt k p) = nodeCount p + 3*k := by
  rw [expandAt, abstraction_nodes, family_nodes]
  omega

theorem chain_nodes (depths : List ℕ) (p : Tower.Tm n) :
    nodeCount (chain depths p) = nodeCount p + 3*depths.sum := by
  induction depths with
  | nil => rfl
  | cons k ks ih =>
    change nodeCount (expandAt k (chain ks p)) = _
    rw [expansion_nodes, ih, List.sum_cons]
    omega

theorem eight_double_expansions (P : Tower.Tm n) :
    AuthoredConv (chain (List.replicate 8 2) P) (expandAt 2 P) ∧
    nodeCount (chain (List.replicate 8 2) P) = nodeCount P + 48 ∧
    nodeCount (expandAt 2 P) = nodeCount P + 6 ∧
    chain (List.replicate 8 2) P ≠ expandAt 2 P := by
  have large := chain_nodes (List.replicate 8 2) P
  have small := expansion_nodes 2 P
  change _ = _ + 48 at large
  refine ⟨chain_fuses _ _, large, small, ?_⟩
  intro eq
  rw [eq, small] at large
  omega

/-- The native identity eliminator observes the two-argument instance. -/
abbrev Recoverable (p : Tower.Tm n) : Prop := Reconstructible 2 p

theorem recoverable_iff (p : Tower.Tm n) : Recoverable p ↔ AuthoredConv p (etaExpand p) :=
  reconstructible_iff 2 p

private theorem reflect_weaken {p q : Tower.Tm n}
    (h : AuthoredConv (rename wk p) (rename wk q)) : AuthoredConv p q := by
  have step : AuthoredConv (inst0 p (rename wk p)) (inst0 p (rename wk q)) :=
    Conv.substitute (subst0 p) h
  rwa [inst0_rename_wk, inst0_rename_wk] at step

theorem expansion_exact_iff (s : Submission n) :
    AuthoredConv s.exact s.expand.exact ↔ Recoverable s.motive := by
  rw [recoverable_iff, exact_conv_iff]
  exact ⟨fun h => reflect_weaken (reflect_weaken h.2.2.1),
    fun h => ⟨.refl _, .refl _, Conv.renameTerms wk (Conv.renameTerms wk h), .refl _⟩⟩

theorem recoverable_family_exact {s t : Submission n}
    (hs : Recoverable s.motive) (ht : Recoverable t.motive) (agree : FamilyAgree s t) :
    AuthoredConv s.exact t.exact :=
  .trans _ _ _ ((expansion_exact_iff s).mpr hs)
    (.trans _ _ _ (expand_family_supportsExact agree) (.symm _ _ ((expansion_exact_iff t).mpr ht)))

/-- Greatest domain among those closed under submitting the expanded
motive as well. Without closure one can instead choose representatives. -/
theorem family_exact_iff (D : Submission n → Prop) (closed : ∀ s, D s → D s.expand) :
    (∀ s t, D s → D t → FamilyAgree s t → AuthoredConv s.exact t.exact) ↔
      ∀ s, D s → Recoverable s.motive := by
  refine ⟨fun ok s hs => (expansion_exact_iff s).mp ?_,fun h s t hs ht =>
    recoverable_family_exact (h s hs) (h t ht)⟩
  exact ok s s.expand hs (closed s hs)
    ⟨.refl _, .refl _, .symm _ _ (motiveBody_etaExpand _), .refl _⟩

theorem expansion_changes_a_submission :
    FamilyAgree etaFirst etaFirst.expand ∧
    ¬ AuthoredConv etaFirst.exact etaFirst.expand.exact :=
  ⟨eta_family_agree,fun h => eta_not_agree ((exact_conv_iff _ _).mp h)⟩

open NativeRelatorConversionParallel in
theorem recoverable_beyond_literal :
    ∃ s : Submission 4, ¬ s.EtaLong ∧ Recoverable s.motive ∧
      AuthoredConv s.exact s.expand.exact := by
  let s := { etaSecond with motive := .app (.lam (.var 0)) etaSecond.motive }
  have reduces : AuthoredConv s.motive etaSecond.motive :=
    Par.sound (Par.betaPi (par_refl (.var 0 : Tower.Tm 5)) (par_refl etaSecond.motive))
  have ok : Recoverable s.motive := ⟨_, reduces⟩
  refine ⟨s, ?_, ok, (expansion_exact_iff _).mpr ok⟩
  rintro ⟨_,eq⟩
  cases eq

/-- A schematic motive is not a long motive. This also witnesses why
closure under expansion matters: a family may authorize only a variable,
with different carriers and methods still possible. -/
theorem variable_interface (i : Fin n) (s t : Submission n)
    (left : s.motive = .var i) (right : t.motive = .var i) (agree : FamilyAgree s t) :
    AuthoredConv s.exact t.exact := by
  apply (exact_conv_iff _ _).mpr
  exact ⟨agree.1,agree.2.1,by rw [left,right]; exact .refl _,agree.2.2.2⟩

theorem no_largest_family_fragment :
    ¬ ∃ D : Submission 4 → Prop,
      (∀ s t, D s → D t → FamilyAgree s t → AuthoredConv s.exact t.exact) ∧
      ∀ C : Submission 4 → Prop,
        (∀ s t, C s → C t → FamilyAgree s t → AuthoredConv s.exact t.exact) →
        ∀ s, C s → D s := by
  rintro ⟨D,sound,greatest⟩
  have first := greatest (fun s => s.motive = .var 1)
    (variable_interface 1) etaFirst rfl
  have second := greatest Submission.EtaLong (fun _ _ => etaLong_family_supportsExact)
    etaSecond etaSecond_etaLong
  exact eta_not_agree ((exact_conv_iff _ _).mp (sound _ _ first second eta_family_agree))

end Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeEliminatorSpines
