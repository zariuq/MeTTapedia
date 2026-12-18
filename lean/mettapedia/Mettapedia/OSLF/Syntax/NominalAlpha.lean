module

public import Mettapedia.OSLF.Syntax.NominalTerms
public import Mathlib.Logic.Relation

/-!
# Alpha-equivalence of raw nominal terms

Alpha-equivalence `≈α` (`AlphaEq`), defined in the style of Gabbay and Pitts. Two binding arguments
`[xs]t` and `[ys]u` are alpha-equivalent when, for cofinitely many lists `cs` of distinct names (the
freshness quantifier И), renaming the binders to `cs` gives alpha-equivalent bodies:
`(xs ⇄ cs) • t ≈α (ys ⇄ cs) • u`. Here `xs ⇄ cs` is `Names.swaps xs cs`, and the swapping acts on the
body only. A single fresh witness suffices (`alphaArgs_cons_iff_exists`): this is the some/any
property of И.

* `≈α` is an **equivalence** (`AlphaEq.refl`, `AlphaEq.symm`, `AlphaEq.trans`) and a
  **congruence** (`AlphaEq.op`, `AlphaArgs.cons_congr`).
* `≈α` is **equivariant** (`AlphaEq.smul`): applying one global permutation to both sides preserves
  it. This is strictly weaker than alpha-invariance, which renames one binder and leaves every other
  occurrence of that atom alone (`NominalControls`).
* It preserves free atoms (`AlphaEq.free_eq`). Permutations agreeing on the free atoms give
  alpha-equivalent results (`AlphaEq.smul_of_eqOn_free`).
* **The support of an alpha-class is the set of free atoms of its representatives**
  (`Alpha.supp_mk`). The support of a raw term is the larger set of its occurring atoms
  (`Raw.supp_eq_occurs`).
* **Second characterization.** `≈α` is the equivalence closure of renaming one binder to a fresh
  atom, anywhere in the term (`alphaEq_iff_eqvGen_renameStep`). The renaming step is `RenameBinder`:
  it renames the binder at one entry of a binder list, where that binder is first named, swaps the
  old and new atom in the body, and requires the new atom to occur neither in the body nor among the
  binders.

## References

* M. J. Gabbay and A. M. Pitts (2002), *A New Approach to Abstract Syntax with Variable Binding*,
  Formal Aspects of Computing 13, 341–363. Alpha-equivalence through a fresh swapping; the
  freshness quantifier И and its some/any property.
* A. M. Pitts (2013), *Nominal Sets*, Cambridge University Press, ch. 4 (abstraction) and ch. 8
  (alpha-equivalence of raw terms over binding signatures).
* B. Aydemir, A. Charguéraud, B. C. Pierce, R. Pollack and S. Weirich (2008), *Engineering Formal
  Metatheory*, POPL 2008, 3–15. Cofinite quantification over fresh names.
* C. Urban (2008), *Nominal Techniques in Isabelle/HOL*, Journal of Automated Reasoning 40,
  327–356. Alpha-equivalence of raw terms via permutations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.Nominal

/-! ## Fresh lists of names -/

namespace Names

variable {σ : Type} [DecidableEq σ]

/-- `cs` consists of distinct atoms, none of them in `L`. -/
def FreshFor {bs : List σ} (cs : Names bs) (L : Finset (Atom σ)) : Prop :=
  cs.atoms.Nodup ∧ ∀ c ∈ cs.atoms, c ∉ L

omit [DecidableEq σ] in
/-- **Fresh names always exist**, computably: the names above every name of `L`. -/
theorem freshFor_above (bs : List σ) (L : Finset (Atom σ)) :
    (above bs (Atom.freshName L)).FreshFor L :=
  ⟨nodup_atoms_above _ _, fun _ hc hcL =>
    absurd (Atom.name_lt_freshName hcL) (Nat.not_lt.mpr (name_mem_atoms_above _ _ hc).1)⟩

omit [DecidableEq σ] in
theorem exists_freshFor (bs : List σ) (L : Finset (Atom σ)) : ∃ cs : Names bs, cs.FreshFor L :=
  ⟨_, freshFor_above bs L⟩

omit [DecidableEq σ] in
theorem FreshFor.mono {bs : List σ} {cs : Names bs} {L L' : Finset (Atom σ)} (h : cs.FreshFor L)
    (hL : L' ⊆ L) : cs.FreshFor L' :=
  ⟨h.1, fun c hc hcL => h.2 c hc (hL hcL)⟩

omit [DecidableEq σ] in
theorem FreshFor.notMem {bs : List σ} {cs : Names bs} {L : Finset (Atom σ)} (h : cs.FreshFor L)
    {c : Atom σ} (hc : c ∈ cs.atoms) : c ∉ L :=
  h.2 c hc

/-- Permuting a list of fresh names gives names fresh for the permuted set. -/
theorem FreshFor.smul {bs : List σ} {cs : Names bs} {L : Finset (Atom σ)} (h : cs.FreshFor L)
    (π : Perm σ) : (π • cs).FreshFor (L.image (π • ·)) := by
  refine ⟨?_, fun c hc hcL => ?_⟩
  · rw [atoms_smul]
    exact h.1.map (MulAction.injective π)
  · rw [atoms_smul, List.mem_map] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    obtain ⟨e, he, hed⟩ := Finset.mem_image.mp hcL
    exact h.2 d hd (MulAction.injective π hed ▸ he)

/-- **Conjugating the binder swappings** by a permutation permutes both name lists. -/
theorem mul_swaps (π : Perm σ) : ∀ {bs : List σ} (xs cs : Names bs),
    π * swaps xs cs = swaps (π • xs) (π • cs) * π
  | _, .nil, .nil => by simp [swaps]
  | _, .cons (s := b) x xs, .cons c cs => by
      rw [swaps, ← mul_assoc, mul_swaps π xs cs, mul_assoc, Perm.mul_swap_eq_swap_mul, ← mul_assoc]
      rfl

theorem smul_swaps_smul {X : Type*} [MulAction (Perm σ) X] (π : Perm σ) {bs : List σ}
    (xs cs : Names bs) (x : X) : π • swaps xs cs • x = swaps (π • xs) (π • cs) • π • x := by
  rw [← mul_smul, mul_swaps, mul_smul]

/-- Renaming the binders `xs` to `cs`, then `cs` to `ds`, agrees with renaming `xs` to `ds` on every
atom outside `cs` and `ds`. -/
theorem swaps_swaps_smul {bs : List σ} (xs cs ds : Names bs) (hcs : cs.atoms.Nodup)
    (hds : ds.atoms.Nodup) (hcx : ∀ c ∈ cs.atoms, c ∉ xs.atoms)
    (hdx : ∀ d ∈ ds.atoms, d ∉ xs.atoms) (hdc : ∀ d ∈ ds.atoms, d ∉ cs.atoms) {a : Atom σ}
    (hac : a ∉ cs.atoms) (had : a ∉ ds.atoms) :
    swaps cs ds • swaps xs cs • a = swaps xs ds • a := by
  by_cases hax : a ∈ xs.atoms
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((find_isSome_iff xs a).mpr hax)
    rw [swaps_smul_of_find xs cs hcs hcx hv, swaps_smul_of_find xs ds hds hdx hv,
      swaps_smul_of_find cs ds hds hdc (find_atomAt cs hcs v)]
    rfl
  · rw [swaps_smul_of_notMem xs cs hax hac, swaps_smul_of_notMem cs ds hac had,
      swaps_smul_of_notMem xs ds hax had]

end Names

open Names

variable {S : Signature} [DecidableEq S.Srt]

/-! ## Alpha-equivalence -/

mutual
/-- **Alpha-equivalence** of raw terms (Gabbay–Pitts 2002). Atoms are alpha-equivalent to
themselves, operator applications argumentwise, and binding arguments through cofinitely many fresh
renamings of their binders. -/
inductive AlphaEq : {s : S.Srt} → Raw S s → Raw S s → Prop
  | atom {s : S.Srt} (n : ℕ) : AlphaEq (Raw.atom (s := s) n) (Raw.atom n)
  | op {s : S.Srt} (o : S.Op s) {args args' : RawArgs S (S.arity o)} :
      AlphaArgs args args' → AlphaEq (Raw.op o args) (Raw.op o args')

/-- Alpha-equivalence of argument lists. A binding argument `[xs]t` is alpha-equivalent to `[ys]u`
when, for every list `cs` of distinct names outside some finite set `L` (the freshness quantifier
И), `(xs ⇄ cs) • t ≈α (ys ⇄ cs) • u`. -/
inductive AlphaArgs : {as : List (List S.Srt × S.Srt)} → RawArgs S as → RawArgs S as → Prop
  | nil : AlphaArgs .nil .nil
  | cons {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)} {xs ys : Names bs}
      {t u : Raw S s} {tl tl' : RawArgs S as} (L : Finset (Atom S.Srt))
      (body : ∀ cs : Names bs, cs.FreshFor L → AlphaEq (swaps xs cs • t) (swaps ys cs • u))
      (tail : AlphaArgs tl tl') : AlphaArgs (.cons xs t tl) (.cons ys u tl')
end

@[inherit_doc] scoped infix:50 " ≈α " => AlphaEq

/-! ### Equivalence -/

mutual
theorem AlphaEq.refl_smul : ∀ {s : S.Srt} (t : Raw S s) (π : Perm S.Srt), AlphaEq (π • t) (π • t)
  | _, .atom _, _ => .atom _
  | _, .op o args, π => .op o (AlphaArgs.refl_smul args π)

theorem AlphaArgs.refl_smul : ∀ {as : List (List S.Srt × S.Srt)} (args : RawArgs S as)
    (π : Perm S.Srt), AlphaArgs (π • args) (π • args)
  | _, .nil, _ => .nil
  | _, .cons xs t tl, π => .cons ∅ (fun cs _ => by
      have := AlphaEq.refl_smul t (swaps (π • xs) cs * π)
      rw [mul_smul] at this
      exact this) (AlphaArgs.refl_smul tl π)
end

@[refl] theorem AlphaEq.refl {s : S.Srt} (t : Raw S s) : AlphaEq t t := by
  simpa using AlphaEq.refl_smul t 1

theorem AlphaArgs.refl {as : List (List S.Srt × S.Srt)} (args : RawArgs S as) :
    AlphaArgs args args := by
  simpa using AlphaArgs.refl_smul args 1

mutual
@[symm] theorem AlphaEq.symm : ∀ {s : S.Srt} {t u : Raw S s}, AlphaEq t u → AlphaEq u t
  | _, _, _, .atom n => .atom n
  | _, _, _, .op o h => .op o (AlphaArgs.symm h)

theorem AlphaArgs.symm : ∀ {as : List (List S.Srt × S.Srt)} {a b : RawArgs S as},
    AlphaArgs a b → AlphaArgs b a
  | _, _, _, .nil => .nil
  | _, _, _, .cons L body tail => .cons L (fun cs h => AlphaEq.symm (body cs h)) (AlphaArgs.symm tail)
end

mutual
@[trans] theorem AlphaEq.trans : ∀ {s : S.Srt} {t u w : Raw S s},
    AlphaEq t u → AlphaEq u w → AlphaEq t w
  | _, _, _, _, .atom _, h => h
  | _, _, _, _, .op o h₁, .op _ h₂ => .op o (AlphaArgs.trans h₁ h₂)

theorem AlphaArgs.trans : ∀ {as : List (List S.Srt × S.Srt)} {a b c : RawArgs S as},
    AlphaArgs a b → AlphaArgs b c → AlphaArgs a c
  | _, _, _, _, .nil, .nil => .nil
  | _, _, _, _, .cons L₁ body₁ tail₁, .cons L₂ body₂ tail₂ =>
      .cons (L₁ ∪ L₂)
        (fun cs h => AlphaEq.trans (body₁ cs (h.mono Finset.subset_union_left))
          (body₂ cs (h.mono Finset.subset_union_right)))
        (AlphaArgs.trans tail₁ tail₂)
end

theorem AlphaEq.equivalence (S : Signature) [DecidableEq S.Srt] (s : S.Srt) :
    Equivalence (AlphaEq (S := S) (s := s)) :=
  ⟨AlphaEq.refl, AlphaEq.symm, AlphaEq.trans⟩

theorem AlphaArgs.equivalence (S : Signature) [DecidableEq S.Srt]
    (as : List (List S.Srt × S.Srt)) : Equivalence (AlphaArgs (S := S) (as := as)) :=
  ⟨AlphaArgs.refl, AlphaArgs.symm, AlphaArgs.trans⟩

/-! ### Equivariance

A global permutation applied to both sides preserves alpha-equivalence. -/

mutual
/-- **Alpha-equivalence is equivariant.** -/
theorem AlphaEq.smul (π : Perm S.Srt) : ∀ {s : S.Srt} {t u : Raw S s},
    AlphaEq t u → AlphaEq (π • t) (π • u)
  | _, _, _, .atom _ => .atom _
  | _, _, _, .op o h => .op o (AlphaArgs.smul π h)

theorem AlphaArgs.smul (π : Perm S.Srt) : ∀ {as : List (List S.Srt × S.Srt)} {a b : RawArgs S as},
    AlphaArgs a b → AlphaArgs (π • a) (π • b)
  | _, _, _, .nil => .nil
  | _, _, _, .cons (xs := xs) (ys := ys) (t := t) (u := u) L body tail =>
      .cons (L.image (π • ·)) (fun cs hcs => by
        have hcs' : (π⁻¹ • cs).FreshFor L := by
          have := hcs.smul π⁻¹
          simpa [Finset.image_image, Function.comp_def] using this
        have := AlphaEq.smul π (body (π⁻¹ • cs) hcs')
        rwa [smul_swaps_smul, smul_swaps_smul, smul_inv_smul] at this)
        (AlphaArgs.smul π tail)
end

theorem AlphaEq.smul_iff (π : Perm S.Srt) {s : S.Srt} {t u : Raw S s} :
    AlphaEq (π • t) (π • u) ↔ AlphaEq t u :=
  ⟨fun h => by simpa using h.smul π⁻¹, AlphaEq.smul π⟩

/-! ### Congruence -/

/-- **Congruence for binding arguments**: alpha-equivalent bodies under the same binders, followed by
alpha-equivalent tails. -/
theorem AlphaArgs.cons_congr {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)}
    (xs : Names bs) {t u : Raw S s} {tl tl' : RawArgs S as} (h : AlphaEq t u)
    (htl : AlphaArgs tl tl') : AlphaArgs (.cons xs t tl) (.cons xs u tl') :=
  .cons ∅ (fun _ _ => h.smul _) htl

/-- Congruence for operators, which is the defining rule. -/
theorem AlphaEq.op_congr {s : S.Srt} (o : S.Op s) {args args' : RawArgs S (S.arity o)}
    (h : AlphaArgs args args') : AlphaEq (Raw.op o args) (Raw.op o args') :=
  .op o h

/-! ### Some/any: one fresh witness suffices -/

/-- **Some/any for binding arguments** (Gabbay–Pitts 2002): `[xs]t ≈α [ys]u` as soon as one list of
distinct names fresh for both sides renames the bodies to alpha-equivalent terms. -/
theorem alphaArgs_cons_iff_exists {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)}
    {xs ys : Names bs} {t u : Raw S s} {tl tl' : RawArgs S as} :
    AlphaArgs (.cons xs t tl) (.cons ys u tl') ↔
      (∃ cs : Names bs,
          cs.FreshFor (t.occurs ∪ u.occurs ∪ xs.atoms.toFinset ∪ ys.atoms.toFinset) ∧
          AlphaEq (swaps xs cs • t) (swaps ys cs • u)) ∧ AlphaArgs tl tl' := by
  constructor
  · rintro (_ | ⟨L, body, tail⟩)
    obtain ⟨cs, hcs⟩ :=
      exists_freshFor bs (L ∪ (t.occurs ∪ u.occurs ∪ xs.atoms.toFinset ∪ ys.atoms.toFinset))
    exact ⟨⟨cs, hcs.mono Finset.subset_union_right, body cs (hcs.mono Finset.subset_union_left)⟩,
      tail⟩
  · rintro ⟨⟨cs, hcs, h⟩, tail⟩
    let K := t.occurs ∪ u.occurs ∪ xs.atoms.toFinset ∪ ys.atoms.toFinset
    refine .cons (K ∪ cs.atoms.toFinset) (fun ds hds => ?_) tail
    have hdsK := hds.mono Finset.subset_union_left
    have hdc : ∀ d ∈ ds.atoms, d ∉ cs.atoms := fun d hd e =>
      hds.notMem hd (Finset.mem_union_right _ (List.mem_toFinset.mpr e))
    have memK : ∀ {c : Atom S.Srt} {B : Finset (Atom S.Srt)}, B ⊆ K → c ∈ B → c ∈ K :=
      fun hB hc => hB hc
    -- Move from `cs` to `ds` on both sides with the swapping product `cs ⇄ ds`.
    have key : ∀ (zs : Names bs) (w : Raw S s), w.occurs ⊆ K → zs.atoms.toFinset ⊆ K →
        swaps cs ds • swaps zs cs • w = swaps zs ds • w := by
      intro zs w hw hz
      rw [← mul_smul]
      refine w.smul_congr fun a ha => ?_
      rw [mul_smul]
      refine swaps_swaps_smul zs cs ds hcs.1 hds.1
        (fun c hc hcz => hcs.notMem hc (memK hz (List.mem_toFinset.mpr hcz)))
        (fun d hd hdz => hdsK.notMem hd (memK hz (List.mem_toFinset.mpr hdz))) hdc
        (fun hac => hcs.notMem hac (memK hw ha)) (fun had => hdsK.notMem had (memK hw ha))
    have := h.smul (swaps cs ds)
    rwa [key xs t (fun a ha => by simp [K, ha]) (fun a ha => by simp [K, ha]),
      key ys u (fun a ha => by simp [K, ha]) (fun a ha => by simp [K, ha])] at this

/-! ### Free atoms -/

/-- Renaming the binders to fresh names and then forgetting them forgets the original binders. -/
theorem free_swaps_sdiff {bs : List S.Srt} {s : S.Srt} (xs cs : Names bs) (t : Raw S s)
    (hcs : cs.FreshFor (t.occurs ∪ xs.atoms.toFinset)) :
    (swaps xs cs • t).free \ cs.atoms.toFinset = t.free \ xs.atoms.toFinset := by
  have hcx : ∀ c ∈ cs.atoms, c ∉ xs.atoms := fun c hc hcx =>
    hcs.notMem hc (Finset.mem_union_right _ (List.mem_toFinset.mpr hcx))
  have hct : ∀ c ∈ cs.atoms, c ∉ t.occurs := fun c hc hct =>
    hcs.notMem hc (Finset.mem_union_left _ hct)
  ext a
  simp only [Raw.free_smul, Finset.mem_sdiff, Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨⟨b, hb, rfl⟩, hbc⟩
    by_cases hbx : b ∈ xs.atoms
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((find_isSome_iff xs b).mpr hbx)
      exact absurd (by rw [swaps_smul_of_find xs cs hcs.1 hcx hv]; exact atomAt_mem_atoms cs v)
        hbc
    · have hbcs : b ∉ cs.atoms := fun e => hct b e (Raw.free_subset_occurs t hb)
      rw [swaps_smul_of_notMem xs cs hbx hbcs]
      exact ⟨hb, hbx⟩
  · rintro ⟨ha, hax⟩
    have hacs : a ∉ cs.atoms := fun e => hct a e (Raw.free_subset_occurs t ha)
    exact ⟨⟨a, ha, swaps_smul_of_notMem xs cs hax hacs⟩, hacs⟩

mutual
/-- **Alpha-equivalent terms have the same free atoms.** -/
theorem AlphaEq.free_eq : ∀ {s : S.Srt} {t u : Raw S s}, AlphaEq t u → t.free = u.free
  | _, _, _, .atom _ => rfl
  | _, _, _, .op _ h => AlphaArgs.free_eq h

theorem AlphaArgs.free_eq : ∀ {as : List (List S.Srt × S.Srt)} {a b : RawArgs S as},
    AlphaArgs a b → a.free = b.free
  | _, _, _, .nil => rfl
  | _, _, _, .cons (xs := xs) (ys := ys) (t := t) (u := u) L body tail => by
      obtain ⟨cs, hcs⟩ :=
        exists_freshFor _ (L ∪ (t.occurs ∪ u.occurs ∪ xs.atoms.toFinset ∪ ys.atoms.toFinset))
      have hb := AlphaEq.free_eq (body cs (hcs.mono Finset.subset_union_left))
      have ht : cs.FreshFor (t.occurs ∪ xs.atoms.toFinset) :=
        hcs.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
      have hu : cs.FreshFor (u.occurs ∪ ys.atoms.toFinset) :=
        hcs.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
      rw [RawArgs.free_cons, RawArgs.free_cons, ← free_swaps_sdiff xs cs t ht,
        ← free_swaps_sdiff ys cs u hu, hb, AlphaArgs.free_eq tail]
end

mutual
/-- **Permutations agreeing on the free atoms give alpha-equivalent terms.** In particular a
permutation fixing the free atoms gives an alpha-variant (`AlphaEq.smul_of_fixes_free`). -/
theorem AlphaEq.smul_of_eqOn_free : ∀ {s : S.Srt} (t : Raw S s) {π π' : Perm S.Srt},
    (∀ a ∈ t.free, π • a = π' • a) → AlphaEq (π • t) (π' • t)
  | s, .atom n, π, π', h => by
      have := congrArg Atom.name (h ⟨s, n⟩ (by simp))
      simp only [Perm.name_smul] at this
      rw [Raw.smul_atom, Raw.smul_atom, this]
  | _, .op _ args, _, _, h => .op _ (AlphaArgs.smul_of_eqOn_free args h)

theorem AlphaArgs.smul_of_eqOn_free : ∀ {as : List (List S.Srt × S.Srt)} (args : RawArgs S as)
    {π π' : Perm S.Srt}, (∀ a ∈ args.free, π • a = π' • a) → AlphaArgs (π • args) (π' • args)
  | _, .nil, _, _, _ => .nil
  | _, .cons xs t tl, π, π', h => by
      rw [RawArgs.free_cons] at h
      refine .cons ((t.occurs ∪ xs.atoms.toFinset).image (π • ·) ∪
          (t.occurs ∪ xs.atoms.toFinset).image (π' • ·)) (fun cs hcs => ?_)
        (AlphaArgs.smul_of_eqOn_free tl fun a ha => h a (Finset.mem_union_right _ ha))
      suffices key : AlphaEq ((swaps (π • xs) cs * π) • t) ((swaps (π' • xs) cs * π') • t) by
        rw [mul_smul, mul_smul] at key
        exact key
      refine AlphaEq.smul_of_eqOn_free t fun a ha => ?_
      rw [mul_smul, mul_smul]
      have freshAt : ∀ (ρ : Perm S.Srt), cs.FreshFor ((t.occurs ∪ xs.atoms.toFinset).image (ρ • ·)) →
          ∀ c ∈ cs.atoms, c ∉ (ρ • xs).atoms := fun ρ hρ c hc hcx => by
        rw [atoms_smul, List.mem_map] at hcx
        obtain ⟨d, hd, rfl⟩ := hcx
        exact hρ.notMem hc (Finset.mem_image_of_mem _ (by simp [hd]))
      have hπ := hcs.mono Finset.subset_union_left
      have hπ' := hcs.mono Finset.subset_union_right
      by_cases hax : a ∈ xs.atoms
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((find_isSome_iff xs a).mpr hax)
        obtain ⟨b, k⟩ := a
        have e1 := find_smul π xs b k
        have e2 := find_smul π' xs b k
        rw [hv] at e1 e2
        exact (swaps_smul_of_find (π • xs) cs hcs.1 (freshAt π hπ) e1).trans
          (swaps_smul_of_find (π' • xs) cs hcs.1 (freshAt π' hπ') e2).symm
      · have hfree : π • a = π' • a :=
          h a (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, by simpa using hax⟩))
        have hnot : ∀ (ρ : Perm S.Srt),
            cs.FreshFor ((t.occurs ∪ xs.atoms.toFinset).image (ρ • ·)) →
            ρ • a ∉ (ρ • xs).atoms ∧ ρ • a ∉ cs.atoms := fun ρ hρ => by
          refine ⟨fun e => hax ?_, fun e => hρ.notMem e (Finset.mem_image_of_mem _ ?_)⟩
          · rw [atoms_smul, List.mem_map] at e
            obtain ⟨d, hd, hde⟩ := e
            rwa [← MulAction.injective ρ hde]
          · exact Finset.mem_union_left _ (Raw.free_subset_occurs t ha)
        rw [swaps_smul_of_notMem _ _ (hnot π hπ).1 (hnot π hπ).2,
          swaps_smul_of_notMem _ _ (hnot π' hπ').1 (hnot π' hπ').2, hfree]
end

/-- A permutation fixing every free atom gives an alpha-variant. -/
theorem AlphaEq.smul_of_fixes_free {s : S.Srt} (t : Raw S s) {π : Perm S.Srt}
    (h : ∀ a ∈ t.free, π • a = a) : AlphaEq (π • t) t := by
  simpa using AlphaEq.smul_of_eqOn_free t (π' := 1) fun a ha => (h a ha).trans (one_smul _ a).symm

/-- **Swapping two atoms that are not free gives an alpha-variant**, although the raw term may
change when either atom occurs bound. -/
theorem AlphaEq.swap_smul_of_notMem_free {s : S.Srt} (t : Raw S s) {b : S.Srt} {m n : ℕ}
    (hm : (⟨b, m⟩ : Atom S.Srt) ∉ t.free) (hn : (⟨b, n⟩ : Atom S.Srt) ∉ t.free) :
    AlphaEq (Perm.swap b m n • t) t :=
  AlphaEq.smul_of_fixes_free t fun _ ha =>
    Perm.swap_smul_of_ne (fun e => hm (e ▸ ha)) (fun e => hn (e ▸ ha))

/-! ## Alpha-classes as a nominal set -/

/-- Alpha-equivalence as a setoid on raw terms of one sort. -/
def alphaSetoid (S : Signature) [DecidableEq S.Srt] (s : S.Srt) : Setoid (Raw S s) :=
  ⟨AlphaEq, AlphaEq.equivalence S s⟩

/-- **Alpha-classes** of raw terms of a sort: the quotient by `≈α`. -/
abbrev Alpha (S : Signature) [DecidableEq S.Srt] (s : S.Srt) : Type := Quotient (alphaSetoid S s)

namespace Alpha

/-- The alpha-class of a raw term. -/
abbrev mk {s : S.Srt} (t : Raw S s) : Alpha S s := Quotient.mk (alphaSetoid S s) t

theorem mk_eq_mk {s : S.Srt} {t u : Raw S s} : mk t = mk u ↔ AlphaEq t u := Quotient.eq

instance {s : S.Srt} : MulAction (Perm S.Srt) (Alpha S s) where
  smul π := Quotient.map (π • ·) fun _ _ h => AlphaEq.smul π h
  one_smul := by
    rintro ⟨t⟩
    exact congrArg mk (one_smul _ t)
  mul_smul π π' := by
    rintro ⟨t⟩
    exact congrArg mk (mul_smul π π' t)

@[simp] theorem smul_mk (π : Perm S.Srt) {s : S.Srt} (t : Raw S s) : π • mk t = mk (π • t) := rfl

/-- **The support of an alpha-class is the set of free atoms** of its representatives. The raw term
itself is supported only by all its occurring atoms (`Raw.supp_eq_occurs`). -/
theorem supp_mk {s : S.Srt} (t : Raw S s) : supp (σ := S.Srt) (mk t) = ↑t.free := by
  apply Set.Subset.antisymm
  · refine supp_subset fun b m n hm hn => ?_
    rw [smul_mk]
    exact mk_eq_mk.mpr (AlphaEq.swap_smul_of_notMem_free t hm hn)
  · intro a ha A hA
    by_contra haA
    obtain ⟨b, m⟩ := a
    let k := Atom.freshName (A ∪ t.occurs)
    have hk : (⟨b, k⟩ : Atom S.Srt) ∉ A ∪ t.occurs := Atom.notMem_of_freshName_le le_rfl
    rw [Finset.mem_union, not_or] at hk
    have hfix := hA b m k haA hk.1
    rw [smul_mk] at hfix
    have hfree := (mk_eq_mk.mp hfix).free_eq
    rw [Raw.free_smul] at hfree
    have : (⟨b, m⟩ : Atom S.Srt) ∈ t.free.image (Perm.swap b m k • ·) := by
      rw [hfree]
      exact ha
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp this
    have hc' : c = ⟨b, k⟩ := by
      have := congrArg (Perm.swap b m k • ·) hce
      simpa [Perm.swap_apply_same, Equiv.swap_apply_left] using this
    exact hk.2 (Raw.free_subset_occurs t (hc' ▸ hc))

/-- **Freshness for an alpha-class is not being free.** -/
theorem fresh_mk_iff {s : S.Srt} (t : Raw S s) (a : Atom S.Srt) : a # mk t ↔ a ∉ t.free := by
  rw [Fresh, supp_mk, Finset.mem_coe]

theorem finitelySupported {s : S.Srt} (t : Alpha S s) : FinitelySupported (σ := S.Srt) t := by
  induction t using Quotient.inductionOn with
  | h t =>
    refine ⟨t.free, fun b m n hm hn => ?_⟩
    change Perm.swap b m n • mk t = mk t
    rw [smul_mk]
    exact mk_eq_mk.mpr (AlphaEq.swap_smul_of_notMem_free t hm hn)

end Alpha

/-! ## Second characterization: renaming one binder at a time -/

/-- **Renaming one binder to a fresh atom.** `RenameBinder a a' xs t xs' t'` renames the binder `a`
at one entry of `xs` to `a'`, where `a` is first named at that entry, so that the entry binds the
body's occurrences of `a`. The new atom `a'` occurs neither in the body nor among the binders, and
the body's occurrences of `a` become `a'` by swapping. -/
inductive RenameBinder {s : S.Srt} :
    Atom S.Srt → Atom S.Srt → {bs : List S.Srt} → Names bs → Raw S s → Names bs → Raw S s → Prop
  | here {b : S.Srt} {bs : List S.Srt} (x y : ℕ) (xs : Names bs) (t : Raw S s) :
      (⟨b, y⟩ : Atom S.Srt) ∉ t.occurs → (⟨b, y⟩ : Atom S.Srt) ∉ xs.atoms →
      RenameBinder ⟨b, x⟩ ⟨b, y⟩ (Names.cons (s := b) x xs) t (.cons y xs) (Perm.swap b x y • t)
  | there {b : S.Srt} {bs : List S.Srt} {a a' : Atom S.Srt} (x : ℕ) {xs xs' : Names bs}
      {t t' : Raw S s} :
      RenameBinder a a' xs t xs' t' → (⟨b, x⟩ : Atom S.Srt) ≠ a → (⟨b, x⟩ : Atom S.Srt) ≠ a' →
      RenameBinder a a' (Names.cons (s := b) x xs) t (.cons x xs') t'

mutual
/-- One renaming of one binder, anywhere in a raw term. -/
inductive RenameStep : {s : S.Srt} → Raw S s → Raw S s → Prop
  | op {s : S.Srt} (o : S.Op s) {args args' : RawArgs S (S.arity o)} :
      RenameStepArgs args args' → RenameStep (.op o args) (.op o args')

/-- One renaming of one binder, anywhere in an argument list. -/
inductive RenameStepArgs : {as : List (List S.Srt × S.Srt)} → RawArgs S as → RawArgs S as → Prop
  | binder {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)} {xs xs' : Names bs}
      {t t' : Raw S s} {a a' : Atom S.Srt} (tl : RawArgs S as) :
      RenameBinder a a' xs t xs' t' → RenameStepArgs (.cons xs t tl) (.cons xs' t' tl)
  | body {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)} (xs : Names bs)
      {t t' : Raw S s} (tl : RawArgs S as) :
      RenameStep t t' → RenameStepArgs (.cons xs t tl) (.cons xs t' tl)
  | tail {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)} (xs : Names bs)
      (t : Raw S s) {tl tl' : RawArgs S as} :
      RenameStepArgs tl tl' → RenameStepArgs (.cons xs t tl) (.cons xs t tl')
end

namespace RenameBinder

variable {s : S.Srt}

theorem old_mem {a a' : Atom S.Srt} {bs : List S.Srt} {xs xs' : Names bs} {t t' : Raw S s}
    (h : RenameBinder a a' xs t xs' t') : a ∈ xs.atoms := by
  induction h with
  | here => simp
  | there _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

theorem new_mem {a a' : Atom S.Srt} {bs : List S.Srt} {xs xs' : Names bs} {t t' : Raw S s}
    (h : RenameBinder a a' xs t xs' t') : a' ∈ xs'.atoms := by
  induction h with
  | here => simp
  | there _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

/-- **A binder renaming does not change the result of renaming all binders to fresh names**, also
after a permutation fixing the old and the new atom is applied to the bodies. -/
theorem swaps_smul_eq {a a' : Atom S.Srt} {bs : List S.Srt} {xs xs' : Names bs} {t t' : Raw S s}
    (h : RenameBinder a a' xs t xs' t') :
    ∀ (π : Perm S.Srt), π • a = a → π • a' = a' → ∀ cs : Names bs,
      cs.FreshFor ((π • t).occurs ∪ xs.atoms.toFinset ∪ xs'.atoms.toFinset) →
      swaps xs' cs • π • t' = swaps xs cs • π • t := by
  induction h with
  | @here b bs x y xs t hyt hyx =>
      intro π ha ha' cs hcs
      cases cs with
      | cons c cs =>
      have hx : π b x = x := congrArg Atom.name ha
      have hy : π b y = y := congrArg Atom.name ha'
      have hyt' : (⟨b, y⟩ : Atom S.Srt) ∉ (π • t).occurs := by
        intro e
        rw [Raw.occurs_smul, Finset.mem_image] at e
        obtain ⟨d, hd, hde⟩ := e
        exact hyt (MulAction.injective π (hde.trans ha'.symm) ▸ hd)
      have hc : (⟨b, c⟩ : Atom S.Srt) ∉ (π • t).occurs := fun e =>
        hcs.notMem List.mem_cons_self (Finset.mem_union_left _ (Finset.mem_union_left _ e))
      rw [Perm.smul_swap_smul, hx, hy, swaps, swaps, mul_smul, mul_smul]
      congr 1
      rw [← mul_smul]
      refine (π • t).smul_congr fun d hd => ?_
      rw [mul_smul]
      have hdy : d ≠ ⟨b, y⟩ := fun e => hyt' (e ▸ hd)
      have hdc : d ≠ ⟨b, c⟩ := fun e => hc (e ▸ hd)
      by_cases hdx : d = ⟨b, x⟩
      · subst hdx
        simp [Perm.swap_apply_same, Equiv.swap_apply_left]
      · rw [Perm.swap_smul_of_ne hdx hdy, Perm.swap_smul_of_ne hdy hdc, Perm.swap_smul_of_ne hdx hdc]
  | @there b bs a a' x xs xs' t t' h hxa hxa' ih =>
      intro π ha ha' cs hcs
      cases cs with
      | cons c cs =>
      have hnd := hcs.1
      rw [atoms_cons, List.nodup_cons] at hnd
      have hcmem : ∀ {d : Atom S.Srt}, d ∈ (Names.cons (s := b) c cs).atoms →
          d ∉ (π • t).occurs ∪ (Names.cons (s := b) x xs).atoms.toFinset ∪
            (Names.cons (s := b) x xs').atoms.toFinset := fun hd => hcs.notMem hd
      have hcx : (⟨b, c⟩ : Atom S.Srt) ∉ xs.atoms := fun e =>
        hcmem List.mem_cons_self (by simp [e])
      have hcx' : (⟨b, c⟩ : Atom S.Srt) ∉ xs'.atoms := fun e =>
        hcmem List.mem_cons_self (by simp [e])
      have hτa : (Perm.swap b x c * π) • a = a := by
        rw [mul_smul, ha]
        exact Perm.swap_smul_of_ne (Ne.symm hxa) (fun e => hcx (e ▸ h.old_mem))
      have hτa' : (Perm.swap b x c * π) • a' = a' := by
        rw [mul_smul, ha']
        exact Perm.swap_smul_of_ne (Ne.symm hxa') (fun e => hcx' (e ▸ h.new_mem))
      have hfresh : cs.FreshFor (((Perm.swap b x c * π) • t).occurs ∪ xs.atoms.toFinset ∪
          xs'.atoms.toFinset) := by
        refine ⟨hnd.2, fun d hd hdL => ?_⟩
        have hdmem : d ∈ (Names.cons (s := b) c cs).atoms := List.mem_cons_of_mem _ hd
        have hdc : d ≠ ⟨b, c⟩ := fun e => hnd.1 (e ▸ hd)
        have hdx : d ≠ ⟨b, x⟩ := fun e => hcmem hdmem (by simp [e])
        rw [mul_smul, Raw.occurs_smul (Perm.swap b x c) (π • t)] at hdL
        simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_image] at hdL
        rcases hdL with (⟨e, he, hed⟩ | hdx') | hdx''
        · have : e = d := by
            have := congrArg (Perm.swap b x c • ·) hed
            simp only [Perm.swap_smul_swap_smul] at this
            rw [this, Perm.swap_smul_of_ne hdx hdc]
          subst this
          exact hcmem hdmem (by simp [he])
        · exact hcmem hdmem (by simp [hdx'])
        · exact hcmem hdmem (by simp [hdx''])
      have := ih (Perm.swap b x c * π) hτa hτa' cs hfresh
      rw [mul_smul, mul_smul] at this
      rw [swaps, swaps, mul_smul, mul_smul]
      exact this

theorem swaps_eq {a a' : Atom S.Srt} {bs : List S.Srt} {xs xs' : Names bs} {t t' : Raw S s}
    (h : RenameBinder a a' xs t xs' t') (cs : Names bs)
    (hcs : cs.FreshFor (t.occurs ∪ xs.atoms.toFinset ∪ xs'.atoms.toFinset)) :
    swaps xs' cs • t' = swaps xs cs • t := by
  have := h.swaps_smul_eq 1 (one_smul _ a) (one_smul _ a') cs (by rwa [one_smul])
  simpa using this

end RenameBinder

mutual
theorem RenameStep.alphaEq : ∀ {s : S.Srt} {t u : Raw S s}, RenameStep t u → AlphaEq t u
  | _, _, _, .op o h => .op o (RenameStepArgs.alphaArgs h)

theorem RenameStepArgs.alphaArgs : ∀ {as : List (List S.Srt × S.Srt)} {a b : RawArgs S as},
    RenameStepArgs a b → AlphaArgs a b
  | _, _, _, .binder (xs := xs) (xs' := xs') (t := t) (t' := t') tl h =>
      .cons (t.occurs ∪ xs.atoms.toFinset ∪ xs'.atoms.toFinset)
        (fun cs hcs => by rw [h.swaps_eq cs hcs])
        (AlphaArgs.refl tl)
  | _, _, _, .body xs tl h => AlphaArgs.cons_congr xs (RenameStep.alphaEq h) (AlphaArgs.refl tl)
  | _, _, _, .tail xs t h => AlphaArgs.cons_congr xs (AlphaEq.refl t) (RenameStepArgs.alphaArgs h)
end

/-- Map an equivalence closure along a function carrying steps to steps. -/
theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {r' : β → β → Prop} (f : α → β)
    (hf : ∀ a b, r a b → r' (f a) (f b)) {a b : α} (h : Relation.EqvGen r a b) :
    Relation.EqvGen r' (f a) (f b) := by
  induction h with
  | rel a b h => exact .rel _ _ (hf a b h)
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- **Renaming every binder of a list to distinct fresh names**, the innermost first, is a chain of
single binder renamings. Each step renames a binder of `xs` to a name of `cs`. -/
theorem renameBinder_chain {s : S.Srt} : ∀ {bs : List S.Srt} (xs cs : Names bs) (t : Raw S s),
    cs.FreshFor (t.occurs ∪ xs.atoms.toFinset) →
    Relation.ReflTransGen
      (fun p q : Names bs × Raw S s =>
        ∃ a a', a ∈ xs.atoms ∧ a' ∈ cs.atoms ∧ RenameBinder a a' p.1 p.2 q.1 q.2)
      (xs, t) (cs, swaps xs cs • t)
  | _, .nil, .nil, t, _ => by
      simp only [swaps, one_smul]
      exact .refl
  | b :: bs, .cons x xs, .cons c cs, t, hcs => by
      have hnd := hcs.1
      rw [atoms_cons, List.nodup_cons] at hnd
      have hcmem : ∀ {d : Atom S.Srt}, d ∈ (Names.cons (s := b) c cs).atoms →
          d ∉ t.occurs ∪ (Names.cons (s := b) x xs).atoms.toFinset := fun hd => hcs.notMem hd
      have hct : (⟨b, c⟩ : Atom S.Srt) ∉ t.occurs := fun e =>
        hcmem (d := ⟨b, c⟩) List.mem_cons_self (by simp [e])
      have hcx : (⟨b, c⟩ : Atom S.Srt) ∉ xs.atoms := fun e =>
        hcmem (d := ⟨b, c⟩) List.mem_cons_self (by simp [e])
      -- The rest of the chain, for the body after the first renaming.
      have hfresh : cs.FreshFor ((Perm.swap b x c • t).occurs ∪ xs.atoms.toFinset) := by
        refine ⟨hnd.2, fun d hd hdL => ?_⟩
        have hdmem : d ∈ (Names.cons (s := b) c cs).atoms := by simp [hd]
        have hdc : d ≠ ⟨b, c⟩ := fun e => hnd.1 (e ▸ hd)
        have hdx : d ≠ ⟨b, x⟩ := fun e => hcmem hdmem (by simp [e])
        simp only [Finset.mem_union, List.mem_toFinset, Raw.occurs_smul, Finset.mem_image] at hdL
        rcases hdL with ⟨e, he, hed⟩ | hdx'
        · have : e = d := by
            have := congrArg (Perm.swap b x c • ·) hed
            simp only [Perm.swap_smul_swap_smul] at this
            rw [this, Perm.swap_smul_of_ne hdx hdc]
          subst this
          exact hcmem hdmem (by simp [he])
        · exact hcmem hdmem (by simp [hdx'])
      have rest := renameBinder_chain xs cs (Perm.swap b x c • t) hfresh
      have lifted : Relation.ReflTransGen
          (fun p q : Names (b :: bs) × Raw S s => ∃ a a', a ∈ (Names.cons (s := b) x xs).atoms ∧
            a' ∈ (Names.cons (s := b) c cs).atoms ∧ RenameBinder a a' p.1 p.2 q.1 q.2)
          (Names.cons (s := b) c xs, Perm.swap b x c • t)
          (Names.cons (s := b) c cs, swaps xs cs • Perm.swap b x c • t) := by
        refine Relation.ReflTransGen.lift
          (fun p : Names bs × Raw S s => ((Names.cons (s := b) c p.1 : Names (b :: bs)), p.2))
          ?_ _ _ rest
        rintro p q ⟨a, a', ha, ha', hr⟩
        exact ⟨a, a', List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ ha',
          .there c hr (fun e => hcx (e ▸ ha)) (fun e => hnd.1 (e ▸ ha'))⟩
      refine Relation.ReflTransGen.head (b := (Names.cons (s := b) c xs, Perm.swap b x c • t))
        ⟨⟨b, x⟩, ⟨b, c⟩, List.mem_cons_self, List.mem_cons_self, .here x c xs t hct hcx⟩ ?_
      rw [swaps, mul_smul]
      exact lifted

mutual
/-- Alpha-equivalent terms are joined by single binder renamings. -/
theorem AlphaEq.eqvGen_renameStep : ∀ {s : S.Srt} {t u : Raw S s},
    AlphaEq t u → Relation.EqvGen RenameStep t u
  | _, _, _, .atom _ => .refl _
  | _, _, _, .op o h =>
      eqvGen_map (Raw.op o) (fun _ _ h => .op o h) (AlphaArgs.eqvGen_renameStep h)

theorem AlphaArgs.eqvGen_renameStep : ∀ {as : List (List S.Srt × S.Srt)} {a b : RawArgs S as},
    AlphaArgs a b → Relation.EqvGen RenameStepArgs a b
  | _, _, _, .nil => .refl _
  | _, _, _, .cons (bs := bs) (s := s) (xs := xs) (ys := ys) (t := t) (u := u) (tl := tl)
      (tl' := tl') L body tail => by
      obtain ⟨cs, hcs⟩ :=
        exists_freshFor bs (L ∪ (t.occurs ∪ u.occurs ∪ xs.atoms.toFinset ∪ ys.atoms.toFinset))
      have hbody := AlphaEq.eqvGen_renameStep (body cs (hcs.mono Finset.subset_union_left))
      have ht : cs.FreshFor (t.occurs ∪ xs.atoms.toFinset) :=
        hcs.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
      have hu : cs.FreshFor (u.occurs ∪ ys.atoms.toFinset) :=
        hcs.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
      have chain : ∀ (zs : Names bs) (w : Raw S s), cs.FreshFor (w.occurs ∪ zs.atoms.toFinset) →
          Relation.EqvGen RenameStepArgs (.cons zs w tl) (.cons cs (swaps zs cs • w) tl) :=
        fun zs w hw => eqvGen_map (fun p : Names bs × Raw S s => RawArgs.cons p.1 p.2 tl)
          (fun _ _ h => by
            obtain ⟨_, _, _, _, hr⟩ := h
            exact .binder tl hr)
          (Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ (renameBinder_chain zs cs w hw))
      refine .trans _ _ _ (chain xs t ht) (.trans _ _ _ ?_ (.trans _ _ _ (.symm _ _ (chain ys u hu))
        (eqvGen_map (RawArgs.cons ys u) (fun _ _ h => .tail ys u h)
          (AlphaArgs.eqvGen_renameStep tail))))
      exact eqvGen_map (fun w => RawArgs.cons cs w tl) (fun _ _ h => .body cs tl h) hbody
end

/-- **Alpha-equivalence is the equivalence closure of renaming one binder to a fresh atom**
(Curry's alpha-conversion), for raw terms. -/
theorem alphaEq_iff_eqvGen_renameStep {s : S.Srt} {t u : Raw S s} :
    AlphaEq t u ↔ Relation.EqvGen RenameStep t u := by
  refine ⟨AlphaEq.eqvGen_renameStep, fun h => ?_⟩
  induction h with
  | rel _ _ h => exact h.alphaEq
  | refl t => exact AlphaEq.refl t
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The same characterization for argument lists. -/
theorem alphaArgs_iff_eqvGen_renameStep {as : List (List S.Srt × S.Srt)} {a b : RawArgs S as} :
    AlphaArgs a b ↔ Relation.EqvGen RenameStepArgs a b := by
  refine ⟨AlphaArgs.eqvGen_renameStep, fun h => ?_⟩
  induction h with
  | rel _ _ h => exact h.alphaArgs
  | refl a => exact AlphaArgs.refl a
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Mettapedia.OSLF.Binding.Nominal
