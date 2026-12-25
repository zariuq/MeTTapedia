module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Basics
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Finite ground presentations

Terms over constants `c₀, c₁, …`, one unary operation `f` and one binary operation `⋆`;
finitely many **ground** equations `G` (no variables). Query: ground terms `s, t`.

**Theorem** (`ground_finSep_iff`). `FinSepG G s t ↔ ¬ DerG G s t`.

Witness: `S` = all subterms of the terms of `G`, `s` and `t` (closed under subterms). The
carrier is `⊥` together with the derivability classes of the members of `S`; `f [a] = [f a']`
and `[a] ⋆ [b] = [a' ⋆ b']` when some such term lies in `S` (with `a' ∈ [a]`, `b' ∈ [b]`),
and `⊥` otherwise; constants outside `S` are `⊥`. Every member of `S` evaluates to its class,
so every equation holds and the classes of `s` and `t` stay apart. Size: at most `|S| + 1`.

Deciding `DerG` (congruence closure on `S`) is classical and not formalized here; this file
proves residual finiteness of finitely presented algebras of this signature, in the form above.
It covers the mono-unary case without universally quantified laws.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.DecidableCases.GroundPresentations

inductive GTm : Type
  | c (n : ℕ) : GTm
  | f (t : GTm) : GTm
  | ap (a b : GTm) : GTm
  deriving DecidableEq

structure GAlg (M : Type) where
  cst : ℕ → M
  un : M → M
  op : M → M → M

def GAlg.ev {M : Type} (A : GAlg M) : GTm → M
  | .c n => A.cst n
  | .f t => A.un (A.ev t)
  | .ap a b => A.op (A.ev a) (A.ev b)

def GModels {M : Type} (A : GAlg M) (G : List (GTm × GTm)) : Prop := ∀ r ∈ G, A.ev r.1 = A.ev r.2

def FinSepG (G : List (GTm × GTm)) (s t : GTm) : Prop :=
  ∃ (M : Type) (_ : Finite M) (A : GAlg M), GModels A G ∧ A.ev s ≠ A.ev t

inductive DerG (G : List (GTm × GTm)) : GTm → GTm → Prop
  | ax {r : GTm × GTm} : r ∈ G → DerG G r.1 r.2
  | refl (t : GTm) : DerG G t t
  | symm {s t : GTm} : DerG G s t → DerG G t s
  | trans {s t u : GTm} : DerG G s t → DerG G t u → DerG G s u
  | congF {a a' : GTm} : DerG G a a' → DerG G (.f a) (.f a')
  | congAp {a a' b b' : GTm} : DerG G a a' → DerG G b b' → DerG G (.ap a b) (.ap a' b')

variable {G : List (GTm × GTm)}

theorem soundG {M : Type} (A : GAlg M) (hA : GModels A G) {s t : GTm} (h : DerG G s t) :
    A.ev s = A.ev t := by
  induction h with
  | ax hr => exact hA _ hr
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congF _ ih => simp only [GAlg.ev, ih]
  | congAp _ _ ih1 ih2 => simp only [GAlg.ev, ih1, ih2]

def subterms : GTm → Finset GTm
  | .c n => {.c n}
  | .f t => insert (.f t) (subterms t)
  | .ap a b => insert (.ap a b) (subterms a ∪ subterms b)

theorem self_mem : ∀ t : GTm, t ∈ subterms t
  | .c _ => by simp [subterms]
  | .f _ => by simp [subterms]
  | .ap _ _ => by simp [subterms]

theorem subterms_trans : ∀ (t : GTm) {u : GTm}, u ∈ subterms t → subterms u ⊆ subterms t
  | .c n, u, h => by simp only [subterms, Finset.mem_singleton] at h; subst h; exact le_rfl
  | .f a, u, h => by
      simp only [subterms, Finset.mem_insert] at h
      rcases h with rfl | h
      · exact le_rfl
      · exact (subterms_trans a h).trans (Finset.subset_insert _ _)
  | .ap a b, u, h => by
      simp only [subterms, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h | h
      · exact le_rfl
      · exact (subterms_trans a h).trans ((Finset.subset_union_left).trans (Finset.subset_insert _ _))
      · exact (subterms_trans b h).trans ((Finset.subset_union_right).trans (Finset.subset_insert _ _))

def setoidG (G : List (GTm × GTm)) : Setoid GTm := ⟨DerG G, ⟨DerG.refl, DerG.symm, DerG.trans⟩⟩

abbrev QG (G : List (GTm × GTm)) := Quotient (setoidG G)

def cl (G : List (GTm × GTm)) (t : GTm) : QG G := Quotient.mk (setoidG G) t

/-! ## The separator -/

section Sep

variable (G) (S : Finset GTm)

abbrev Car := Option ↥(cl G '' (S : Set GTm))

open Classical in
noncomputable def sepAlg : GAlg (Car G S) where
  cst n := if h : GTm.c n ∈ S then some ⟨cl G (.c n), .c n, h, rfl⟩ else none
  un x := match x with
    | some x =>
        if h : ∃ a, GTm.f a ∈ S ∧ cl G a = x.1 then
          some ⟨cl G (.f (Classical.choose h)), .f (Classical.choose h), (Classical.choose_spec h).1, rfl⟩
        else none
    | none => none
  op x y := match x, y with
    | some x, some y =>
        if h : ∃ p : GTm × GTm, GTm.ap p.1 p.2 ∈ S ∧ cl G p.1 = x.1 ∧ cl G p.2 = y.1 then
          some ⟨cl G (.ap (Classical.choose h).1 (Classical.choose h).2),
            .ap (Classical.choose h).1 (Classical.choose h).2, (Classical.choose_spec h).1, rfl⟩
        else none
    | _, _ => none

instance : Finite (Car G S) :=
  haveI : Finite ↥(cl G '' (S : Set GTm)) := ((S.finite_toSet).image (cl G)).to_subtype
  inferInstance

variable (hS : ∀ u ∈ S, subterms u ⊆ S)
include hS

theorem sep_ev : ∀ u : GTm, (hu : u ∈ S) → (sepAlg G S).ev u = some ⟨cl G u, u, hu, rfl⟩
  | .c n, hu => by simp [GAlg.ev, sepAlg, hu]
  | .f a, hu => by
      have ha : a ∈ S := hS _ hu (by simp [subterms, self_mem])
      have h : ∃ a', GTm.f a' ∈ S ∧ cl G a' = cl G a := ⟨a, hu, rfl⟩
      rw [GAlg.ev, sep_ev a ha]
      simp only [sepAlg]
      split_ifs
      congr 2
      exact Quotient.sound (s := setoidG G)
        (DerG.congF (Quotient.exact (Classical.choose_spec h).2))
  | .ap a b, hu => by
      have ha : a ∈ S := hS _ hu (by simp [subterms, self_mem])
      have hb : b ∈ S := hS _ hu (by simp [subterms, self_mem])
      have h : ∃ p : GTm × GTm, GTm.ap p.1 p.2 ∈ S ∧ cl G p.1 = cl G a ∧ cl G p.2 = cl G b :=
        ⟨(a, b), hu, rfl, rfl⟩
      rw [GAlg.ev, sep_ev a ha, sep_ev b hb]
      simp only [sepAlg]
      split_ifs
      congr 2
      exact Quotient.sound (s := setoidG G)
        (DerG.congAp (Quotient.exact (Classical.choose_spec h).2.1)
          (Quotient.exact (Classical.choose_spec h).2.2))

end Sep

/-- The closed set of subterms of a list of terms. -/
def closure (L : List GTm) : Finset GTm := L.toFinset.biUnion subterms

theorem closure_closed (L : List GTm) : ∀ u ∈ closure L, subterms u ⊆ closure L := by
  intro u hu
  obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.mp hu
  exact (subterms_trans t hut).trans (Finset.subset_biUnion_of_mem _ ht)

theorem mem_closure (L : List GTm) (t : GTm) (ht : t ∈ L) : t ∈ closure L :=
  Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht, self_mem t⟩

/-- A finite model separates `s` and `t` exactly if the ground equations `G` do not derive `s ≈ t`.
-/
theorem ground_finSep_iff (G : List (GTm × GTm)) (s t : GTm) :
    FinSepG G s t ↔ ¬ DerG G s t := by
  constructor
  · rintro ⟨M, hM, A, hA, hne⟩ hd
    exact hne (soundG A hA hd)
  · intro hnd
    let L : List GTm := s :: t :: G.flatMap fun r => [r.1, r.2]
    let S := closure L
    have hS := closure_closed L
    have hmem : ∀ u ∈ L, u ∈ S := fun u hu => mem_closure L u hu
    refine ⟨Car G S, inferInstance, sepAlg G S, ?_, ?_⟩
    · intro r hr
      have h1 : r.1 ∈ S := hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨r, hr, by simp⟩)))
      have h2 : r.2 ∈ S := hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨r, hr, by simp⟩)))
      rw [sep_ev G S hS _ h1, sep_ev G S hS _ h2]
      congr 2
      exact Quotient.sound (s := setoidG G) (DerG.ax hr)
    · have hs : s ∈ S := hmem _ (by simp [L])
      have ht : t ∈ S := hmem _ (by simp [L])
      rw [sep_ev G S hS _ hs, sep_ev G S hS _ ht]
      intro h
      exact hnd (Quotient.exact (congrArg Subtype.val (Option.some.inj h)))

/-- The separator has at most `|S| + 1` elements. -/
theorem sep_card (G : List (GTm × GTm)) (S : Finset GTm) : Nat.card (Car G S) ≤ S.card + 1 := by
  rw [Finite.card_option]
  have := Set.ncard_image_le (f := cl G) (s := (S : Set GTm)) S.finite_toSet
  rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq] at this
  omega

end Mettapedia.UniversalAlgebra.FiniteSeparation.DecidableCases.GroundPresentations
