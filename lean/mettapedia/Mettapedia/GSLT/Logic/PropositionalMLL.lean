module

public import Mettapedia.GSLT.Core.StepFree
public import Mathlib.Data.List.Perm.Basic
public import Mettapedia.GSLT.Core.GSLT

/-!
# Propositional MLL as a GSLT

Multiplicative fragment only: atom, dual atom, tensor, par, one, bot.
No additives, no exponentials, no first-order structure.

The *logic* is a one-sided sequent calculus (`Derives`). Untyped proof
terms carry a cut-elimination GSLT (`mllCutGSLT`), same shape as
classical `PropositionalCut`. Duality is an involution on formulas.
Typed Hauptsatz (`hauptsatz`) is admissibility of cut on `Derives`, not a
rewrite of `CutStep`. `CutStep` is the principal untyped fragment only.

This is not `SoundCut` and not proofs-as-sessions.

No Foundation. No LanguageDef.Source.

## References

- Jean-Yves Girard, "Linear Logic", *Theoretical Computer Science* 50(1):1–101 (1987), §2.5
  (one-sided sequent calculus for MLL and the Hauptsatz / cut-elimination theorem).
- Frank Pfenning, "Structural Cut Elimination: I. Intuitionistic and Classical Logic",
  *Information and Computation* 157(1–2):84–141 (2000) (separating structural cut commutation
  from principal formula reductions).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Logic.PropositionalMLL

open Mettapedia.GSLT

inductive Formula where
  | atom : Nat → Formula
  | natom : Nat → Formula
  | tensor : Formula → Formula → Formula
  | par : Formula → Formula → Formula
  | one : Formula
  | bot : Formula
deriving DecidableEq

def dual : Formula → Formula
  | .atom n => .natom n
  | .natom n => .atom n
  | .tensor A B => .par (dual A) (dual B)
  | .par A B => .tensor (dual A) (dual B)
  | .one => .bot
  | .bot => .one

theorem dual_involutive (A : Formula) : dual (dual A) = A := by
  induction A with
  | tensor _ _ ihA ihB | par _ _ ihA ihB => simp [dual, ihA, ihB]
  | _ => rfl

inductive DualEq : Formula → Formula → Prop where
  | refl (A : Formula) : DualEq A A
  | symm {A B} : DualEq A B → DualEq B A
  | trans {A B C} : DualEq A B → DualEq B C → DualEq A C
  | tensor {A A' B B'} : DualEq A A' → DualEq B B' →
      DualEq (.tensor A B) (.tensor A' B')
  | par {A A' B B'} : DualEq A A' → DualEq B B' →
      DualEq (.par A B) (.par A' B')
  | dual_dual (A : Formula) : DualEq (dual (dual A)) A

def mllEqGSLT : GSLT :=
  GSLT.equationOnly (Formula) (⟨DualEq, ⟨DualEq.refl, DualEq.symm, DualEq.trans⟩⟩)

theorem mllEq_no_step (A B : Formula) : ¬ mllEqGSLT.Step A B :=
  fun h => h

theorem dual_dual_eq (A : Formula) : DualEq (dual (dual A)) A :=
  DualEq.dual_dual A

/-! ## One-sided sequent calculus (the logic) -/

inductive Derives : List Formula → Type where
  | ax (n : Nat) : Derives [.atom n, .natom n]
  | one : Derives [.one]
  | bot {Γ} : Derives Γ → Derives (.bot :: Γ)
  | tensor {A B Γ Δ} :
      Derives (A :: Γ) → Derives (B :: Δ) →
        Derives (.tensor A B :: (Γ ++ Δ))
  | par {A B Γ} :
      Derives (A :: B :: Γ) → Derives (.par A B :: Γ)
  | cut {A Γ Δ} :
      Derives (A :: Γ) → Derives (dual A :: Δ) → Derives (Γ ++ Δ)
  | ex {Γ Δ} : Derives Γ → List.Perm Γ Δ → Derives Δ

/-! ## Untyped proofs and cut-elimination -/

inductive Proof where
  | ax : Nat → Proof
  | oneIntro : Proof
  | botIntro : Proof → Proof
  | tensorIntro : Proof → Proof → Proof
  | parIntro : Proof → Proof
  | cut : Formula → Proof → Proof → Proof
deriving DecidableEq

def forget {Γ : List Formula} : Derives Γ → Proof
  | .ax n => .ax n
  | .one => .oneIntro
  | .bot d => .botIntro (forget d)
  | .tensor dp dq => .tensorIntro (forget dp) (forget dq)
  | .par d => .parIntro (forget d)
  | .cut (A := A) dp dn => .cut A (forget dp) (forget dn)
  | .ex d _ => forget d

inductive CutStep : Proof → Proof → Prop where
  | axLeft (n : Nat) (p : Proof) :
      CutStep (.cut (.atom n) (.ax n) p) p
  | axRight (n : Nat) (p : Proof) :
      CutStep (.cut (.natom n) p (.ax n)) p
  | oneBot (p : Proof) :
      CutStep (.cut .one .oneIntro (.botIntro p)) p
  | botOne (p : Proof) :
      CutStep (.cut .bot (.botIntro p) .oneIntro) p
  | tensorPar (A B : Formula) (p q r : Proof) :
      CutStep
        (.cut (.tensor A B) (.tensorIntro p q) (.parIntro r))
        (.cut A p (.cut B q r))
  | parTensor (A B : Formula) (r p q : Proof) :
      CutStep
        (.cut (.par A B) (.parIntro r) (.tensorIntro p q))
        (.cut B (.cut A r p) q)

def mllCutGSLT : GSLT where
  Term := Proof
  equations := ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩
  rewrites := CutStep
  rewrites_resp_left := fun htt step => ⟨_, htt ▸ step, rfl⟩
  rewrites_resp_right := fun step huu => huu ▸ step

inductive HasCut : Proof → Prop where
  | atRoot {A p q} : HasCut (.cut A p q)
  | botIntro {p} : HasCut p → HasCut (.botIntro p)
  | tensorIntro_left {p q} : HasCut p → HasCut (.tensorIntro p q)
  | tensorIntro_right {p q} : HasCut q → HasCut (.tensorIntro p q)
  | parIntro {p} : HasCut p → HasCut (.parIntro p)

def CutFree (p : Proof) : Prop := ¬ HasCut p

theorem ax_cutFree (n : Nat) : CutFree (.ax n) := fun h => nomatch h

theorem oneIntro_cutFree : CutFree .oneIntro := fun h => nomatch h

def Derives.CutFree {Γ : List Formula} : Derives Γ → Prop
  | .ax _ => True
  | .one => True
  | .bot d => Derives.CutFree d
  | .tensor dp dq => Derives.CutFree dp ∧ Derives.CutFree dq
  | .par d => Derives.CutFree d
  | .cut _ _ => False
  | .ex d _ => Derives.CutFree d

theorem forget_cutFree {Γ : List Formula} :
    (d : Derives Γ) → Derives.CutFree d → CutFree (forget d)
  | .ax n, _ => ax_cutFree n
  | .one, _ => oneIntro_cutFree
  | .bot d, hf => fun contra => by cases contra with | botIntro hp => exact forget_cutFree d hf hp
  | .tensor dp dq, hf => fun contra => by
      cases contra with
      | tensorIntro_left hp => exact forget_cutFree dp hf.1 hp
      | tensorIntro_right hq => exact forget_cutFree dq hf.2 hq
  | .par d, hf => fun contra => by cases contra with | parIntro hp => exact forget_cutFree d hf hp
  | .cut _ _, hf => hf.elim
  | .ex d _, hf => forget_cutFree d hf

def proofSize : Proof → Nat
  | .ax _ => 1
  | .oneIntro => 1
  | .botIntro p => proofSize p + 1
  | .tensorIntro p q => proofSize p + proofSize q + 1
  | .parIntro p => proofSize p + 1
  | .cut _ p q => proofSize p + proofSize q + 1

theorem proofSize_pos (p : Proof) : 0 < proofSize p := by
  cases p <;> simp [proofSize]

theorem cutStep_decreases {p q : Proof} (h : CutStep p q) :
    proofSize q < proofSize p := by
  cases h <;> simp [proofSize] <;> omega

theorem cutStep_source_hasCut {p q : Proof} (h : CutStep p q) : HasCut p := by
  cases h <;> exact HasCut.atRoot

/-! ## Measures for cut elimination

The cut-elimination measure is lexicographic: first the size of the cut
formula, then the total height of the two derivations. Duality preserves
formula size, so the measure is symmetric in the two premises.
-/

def formulaSize : Formula → Nat
  | .atom _ => 1
  | .natom _ => 1
  | .one => 1
  | .bot => 1
  | .tensor A B => formulaSize A + formulaSize B + 1
  | .par A B => formulaSize A + formulaSize B + 1

theorem formulaSize_pos (A : Formula) : 0 < formulaSize A := by
  cases A <;> simp [formulaSize]

theorem formulaSize_dual (A : Formula) : formulaSize (dual A) = formulaSize A := by
  induction A with
  | tensor _ _ ihA ihB | par _ _ ihA ihB => simp [dual, formulaSize, ihA, ihB]
  | _ => rfl

def height {Γ : List Formula} : Derives Γ → Nat
  | .ax _ => 0
  | .one => 0
  | .bot d => height d + 1
  | .tensor dp dq => height dp + height dq + 1
  | .par d => height d + 1
  | .cut dp dn => height dp + height dn + 1
  | .ex d _ => height d + 1

@[simp] theorem cutFree_ex {Γ Δ : List Formula} (d : Derives Γ) (p : Γ.Perm Δ) :
    (Derives.ex d p).CutFree ↔ d.CutFree := Iff.rfl

@[simp] theorem cutFree_bot {Γ : List Formula} (d : Derives Γ) :
    (Derives.bot d).CutFree ↔ d.CutFree := Iff.rfl

@[simp] theorem cutFree_tensor {A B : Formula} {Γ Δ : List Formula}
    (dp : Derives (A :: Γ)) (dq : Derives (B :: Δ)) :
    (Derives.tensor dp dq).CutFree ↔ (dp.CutFree ∧ dq.CutFree) := Iff.rfl

@[simp] theorem cutFree_par {A B : Formula} {Γ : List Formula}
    (d : Derives (A :: B :: Γ)) :
    (Derives.par d).CutFree ↔ d.CutFree := Iff.rfl

@[simp] theorem cutFree_cut {A : Formula} {Γ Δ : List Formula}
    (dp : Derives (A :: Γ)) (dn : Derives (dual A :: Δ)) :
    (Derives.cut dp dn).CutFree ↔ False := Iff.rfl

/-! ## Permutation plumbing

Sequents are lists with an explicit exchange rule, so cut elimination is
stated up to permutation: the cut formula need not be at the head of the
derived sequent.
-/

/-- A permuted cons either matches the head or hides the formula in the tail. -/
theorem perm_cons_split {p A : Formula} {L Γ : List Formula}
    (h : (p :: L).Perm (A :: Γ)) :
    (p = A ∧ L.Perm Γ) ∨ (∃ L', L.Perm (A :: L') ∧ Γ.Perm (p :: L')) := by
  by_cases hpa : p = A
  · subst hpa; exact Or.inl ⟨rfl, h.cons_inv⟩
  · have hmemL : A ∈ L :=
      (List.mem_cons.1 ((h.mem_iff).2 (by simp))).resolve_left (Ne.symm hpa)
    have hL : L.Perm (A :: L.erase A) := List.perm_cons_erase hmemL
    exact Or.inr ⟨L.erase A, hL,
      (h.symm.trans ((hL.cons p).trans (List.Perm.swap A p (L.erase A)))).cons_inv⟩

/-- A formula permuted out of a concatenation comes from one side of it. -/
theorem perm_append_cons_split {A : Formula} {Γ₁ Γ₂ L : List Formula}
    (h : (Γ₁ ++ Γ₂).Perm (A :: L)) :
    (∃ Γ₁', Γ₁.Perm (A :: Γ₁') ∧ L.Perm (Γ₁' ++ Γ₂)) ∨
      (∃ Γ₂', Γ₂.Perm (A :: Γ₂') ∧ L.Perm (Γ₁ ++ Γ₂')) := by
  rcases List.mem_append.1 ((h.mem_iff (a := A)).2 List.mem_cons_self) with h1 | h2
  · exact Or.inl ⟨Γ₁.erase A, List.perm_cons_erase h1,
      (h.symm.trans ((List.perm_cons_erase h1).append_right Γ₂)).cons_inv⟩
  · exact Or.inr ⟨Γ₂.erase A, List.perm_cons_erase h2,
      (h.symm.trans (((List.perm_cons_erase h2).append_left Γ₁).trans List.perm_middle)).cons_inv⟩

theorem perm_swap (a b : Formula) : List.Perm [a, b] [b, a] :=
  List.Perm.swap b a []

theorem perm_cycle3 (x y z : Formula) : List.Perm [x, y, z] [y, z, x] :=
  (List.Perm.swap y x [z]).trans (List.Perm.cons y (List.Perm.swap z x []))

/-- Moving the middle block of a triple concatenation past the last one. -/
theorem perm_append_mid (X Y Z : List Formula) :
    ((X ++ Y) ++ Z).Perm ((X ++ Z) ++ Y) := by
  simpa [List.append_assoc] using (List.perm_append_comm (l₁ := Y) (l₂ := Z)).append_left X

private theorem perm_pull2 {X A B : Formula} {L L' : List Formula} (h : L.Perm (X :: L')) :
    (A :: B :: L).Perm (X :: A :: B :: L') :=
  (((h.cons B).trans (List.Perm.swap X B L')).cons A).trans (List.Perm.swap X A (B :: L'))

/-! ## Generic right-commutation and principal cut reductions

In one-sided MLL (Girard 1987, §2.5; Pfenning 2000), every non-atomic right-premise
cut elimination (`bot_inversion`, `one_cut`, `tensorCut`, `parCut`) commutes through
all non-principal rules identically, differing only when the right premise's last rule
introduces the cut formula principally.
-/

private theorem cut_commute_right {F : Formula} {Γ₀ : List Formula}
    (hNotAx : ∀ n, F ≠ .atom n ∧ F ≠ .natom n)
    (hOne : ∀ Δ, [Formula.one].Perm (F :: Δ) → ∃ d : Derives (Γ₀ ++ Δ), d.CutFree)
    (hBot : ∀ {G Δ} (f : Derives G), f.CutFree → Formula.bot = F → G.Perm Δ →
      ∃ d : Derives (Γ₀ ++ Δ), d.CutFree)
    (hTensor : ∀ {P Q Ga Gb Δ} (f₁ : Derives (P :: Ga)) (f₂ : Derives (Q :: Gb)),
      f₁.CutFree → f₂.CutFree → Formula.tensor P Q = F → (Ga ++ Gb).Perm Δ →
      ∃ d : Derives (Γ₀ ++ Δ), d.CutFree)
    (hPar : ∀ {P Q G Δ} (f : Derives (P :: Q :: G)), f.CutFree → Formula.par P Q = F → G.Perm Δ →
      ∃ d : Derives (Γ₀ ++ Δ), d.CutFree) :
    ∀ {Δ' : List Formula} (d : Derives Δ'), d.CutFree →
      ∀ (Δ : List Formula), Δ'.Perm (F :: Δ) → ∃ d' : Derives (Γ₀ ++ Δ), d'.CutFree := by
  intro Δ' d
  induction d with
  | ax n =>
      intro _ Δ h
      have hmem : F ∈ [Formula.atom n, Formula.natom n] := (h.mem_iff).2 (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact absurd rfl (hNotAx n).1
      · exact absurd rfl (hNotAx n).2
  | one => intro _ Δ h; exact hOne Δ h
  | @bot G f ih =>
      intro hcf Δ h
      rcases perm_cons_split h with ⟨heq, hΔ⟩ | ⟨L', hG, hΔ⟩
      · exact hBot f hcf heq hΔ
      · obtain ⟨g, hg⟩ := ih hcf L' hG
        exact ⟨Derives.ex (Derives.bot g) (((hΔ.append_left Γ₀).trans List.perm_middle).symm), hg⟩
  | @tensor P Q Ga Gb f₁ f₂ ih₁ ih₂ =>
      intro hcf Δ h
      rcases perm_cons_split h with ⟨heq, hΔ⟩ | ⟨L', hGab, hΔ⟩
      · exact hTensor f₁ f₂ hcf.1 hcf.2 heq hΔ
      · rcases perm_append_cons_split hGab with ⟨Ga', hGa, hL⟩ | ⟨Gb', hGb, hL⟩
        · obtain ⟨g, hg⟩ := ih₁ hcf.1 (P :: Ga') ((hGa.cons P).trans (List.Perm.swap F P Ga'))
          have hperm : (Formula.tensor P Q :: ((Γ₀ ++ Ga') ++ Gb)).Perm (Γ₀ ++ Δ) := by
            rw [List.append_assoc]
            exact (((hL.symm.append_left Γ₀).cons _).trans List.perm_middle.symm).trans (hΔ.symm.append_left Γ₀)
          exact ⟨Derives.ex (Derives.tensor (Derives.ex g List.perm_middle) f₂) hperm, hg, hcf.2⟩
        · obtain ⟨g, hg⟩ := ih₂ hcf.2 (Q :: Gb') ((hGb.cons Q).trans (List.Perm.swap F Q Gb'))
          have hswap : (Ga ++ (Γ₀ ++ Gb')).Perm (Γ₀ ++ (Ga ++ Gb')) := by
            simpa [List.append_assoc] using (List.perm_append_comm (l₁ := Ga) (l₂ := Γ₀)).append_right Gb'
          have hperm : (Formula.tensor P Q :: (Ga ++ (Γ₀ ++ Gb'))).Perm (Γ₀ ++ Δ) :=
            (hswap.cons _).trans
              ((((hL.symm.append_left Γ₀).cons _).trans List.perm_middle.symm).trans (hΔ.symm.append_left Γ₀))
          exact ⟨Derives.ex (Derives.tensor f₁ (Derives.ex g List.perm_middle)) hperm, hcf.1, hg⟩
  | @par P Q G f ih =>
      intro hcf Δ h
      rcases perm_cons_split h with ⟨heq, hΔ⟩ | ⟨L', hG, hΔ⟩
      · exact hPar f hcf heq hΔ
      · obtain ⟨g, hg⟩ := ih hcf (P :: Q :: L') (perm_pull2 hG)
        exact ⟨Derives.ex (Derives.par (Derives.ex g (List.perm_middle.trans (List.Perm.cons P List.perm_middle))))
          (((hΔ.append_left Γ₀).trans List.perm_middle).symm), hg⟩
  | cut _ _ => intro hcf; exact False.elim hcf
  | @ex _ _ _ q ih => intro hcf Δ h; exact ih hcf Δ (q.trans h)

theorem bot_inversion : ∀ {Δ' : List Formula} (d : Derives Δ'), d.CutFree →
    ∀ (Δ : List Formula), Δ'.Perm (Formula.bot :: Δ) →
      ∃ d' : Derives Δ, d'.CutFree :=
  cut_commute_right (F := .bot) (Γ₀ := [])
    (fun _ => ⟨by simp, by simp⟩)
    (fun _ h => by have := (h.mem_iff (a := .bot)).2 List.mem_cons_self; simp at this)
    (fun f hcf _ hΔ => ⟨Derives.ex f hΔ, hcf⟩)
    (fun _ _ _ _ heq _ => Formula.noConfusion heq)
    (fun _ _ heq _ => Formula.noConfusion heq)

theorem one_cut : ∀ {Δ' : List Formula} (d : Derives Δ'), d.CutFree →
    ∀ (Δ Γ₀ : List Formula) (e : Derives Γ₀), e.CutFree →
      Δ'.Perm (Formula.one :: Δ) →
      ∃ d' : Derives (Γ₀ ++ Δ), d'.CutFree :=
  fun d hcf Δ Γ₀ e hcfe h =>
    cut_commute_right (F := .one) (Γ₀ := Γ₀)
      (fun _ => ⟨by simp, by simp⟩)
      (fun Δ₁ h1 => by
        have hp : Γ₀.Perm (Γ₀ ++ Δ₁) := by simpa using h1.cons_inv.append_left Γ₀
        exact ⟨Derives.ex e hp, hcfe⟩)
      (fun _ _ heq _ => Formula.noConfusion heq)
      (fun _ _ _ _ heq _ => Formula.noConfusion heq)
      (fun _ _ heq _ => Formula.noConfusion heq)
      d hcf Δ h

/-- The ability to eliminate a cut on one fixed formula. -/
abbrev CutAbility (X : Formula) : Prop :=
  ∀ (Λ₁ Λ₂ Γ Δ : List Formula) (x : Derives Λ₁) (y : Derives Λ₂),
    x.CutFree → y.CutFree → Λ₁.Perm (X :: Γ) → Λ₂.Perm (dual X :: Δ) →
    ∃ d : Derives (Γ ++ Δ), d.CutFree

theorem tensorCut {B C : Formula} (cutB : CutAbility B) (cutC : CutAbility C)
    {Γ₁ Γ₂ : List Formula} (e₁ : Derives (B :: Γ₁)) (e₂ : Derives (C :: Γ₂))
    (cfe₁ : e₁.CutFree) (cfe₂ : e₂.CutFree) :
    ∀ {Δ' : List Formula} (d₂ : Derives Δ'), d₂.CutFree →
      ∀ (Δ : List Formula), Δ'.Perm (Formula.par (dual B) (dual C) :: Δ) →
        ∃ d : Derives ((Γ₁ ++ Γ₂) ++ Δ), d.CutFree :=
  cut_commute_right (F := .par (dual B) (dual C)) (Γ₀ := Γ₁ ++ Γ₂)
    (fun _ => ⟨by simp, by simp⟩)
    (fun _ h => by have := (h.mem_iff (a := .par (dual B) (dual C))).2 List.mem_cons_self; simp at this)
    (fun _ _ heq _ => Formula.noConfusion heq)
    (fun _ _ _ _ heq _ => Formula.noConfusion heq)
    (fun {P Q G Δ₁} f hcf heq hG => by
      injection heq with hP hQ; subst hP hQ
      obtain ⟨d, hd⟩ := cutB _ _ _ _ e₁ f cfe₁ hcf (List.Perm.refl _) (List.Perm.refl _)
      obtain ⟨d'', hd''⟩ := cutC _ _ _ _ e₂ (Derives.ex d List.perm_middle) cfe₂ hd (List.Perm.refl _) (List.Perm.refl _)
      have hp : (Γ₂ ++ (Γ₁ ++ G)).Perm ((Γ₁ ++ Γ₂) ++ Δ₁) := by
        simpa [List.append_assoc] using (List.perm_append_comm.append_right G).trans (hG.append_left (Γ₁ ++ Γ₂))
      exact ⟨Derives.ex d'' hp, hd''⟩)

theorem parCut {B C : Formula} (cutB : CutAbility B) (cutC : CutAbility C)
    {Γ₀ : List Formula} (e : Derives (B :: C :: Γ₀)) (cfe : e.CutFree) :
    ∀ {Δ' : List Formula} (d₂ : Derives Δ'), d₂.CutFree →
      ∀ (Δ : List Formula), Δ'.Perm (Formula.tensor (dual B) (dual C) :: Δ) →
        ∃ d : Derives (Γ₀ ++ Δ), d.CutFree :=
  cut_commute_right (F := .tensor (dual B) (dual C)) (Γ₀ := Γ₀)
    (fun _ => ⟨by simp, by simp⟩)
    (fun _ h => by have := (h.mem_iff (a := .tensor (dual B) (dual C))).2 List.mem_cons_self; simp at this)
    (fun _ _ heq _ => Formula.noConfusion heq)
    (fun {P Q Ga Gb Δ₁} f₁ f₂ hcf₁ hcf₂ heq hperm => by
      injection heq with hP hQ; subst hP hQ
      obtain ⟨g, hg⟩ := cutB (B :: C :: Γ₀) (dual B :: Ga) (C :: Γ₀) Ga e f₁ cfe hcf₁ (List.Perm.refl _) (List.Perm.refl _)
      obtain ⟨g2, hg2⟩ := cutC ((C :: Γ₀) ++ Ga) (dual C :: Gb) (Γ₀ ++ Ga) Gb g f₂ hg hcf₂ (List.Perm.refl _) (List.Perm.refl _)
      have hp : ((Γ₀ ++ Ga) ++ Gb).Perm (Γ₀ ++ Δ₁) := by
        rw [List.append_assoc]; exact hperm.append_left Γ₀
      exact ⟨Derives.ex g2 hp, hg2⟩)
    (fun _ _ heq _ => Formula.noConfusion heq)

/-! ## Cut admissibility

Lexicographic induction: the cut formula shrinks in the principal cases, and
the height of the left derivation shrinks when the cut formula sits in the
context of its last rule. The right-hand analysis is `tensorCut`, `parCut`,
`bot_inversion` and `one_cut`.
-/

theorem cutAdmissible :
    ∀ (n : Nat) (A : Formula), formulaSize A ≤ n →
      ∀ (hgt : Nat) (Λ₁ Λ₂ Γ Δ : List Formula)
        (d₁ : Derives Λ₁) (d₂ : Derives Λ₂),
        height d₁ ≤ hgt → d₁.CutFree → d₂.CutFree →
        Λ₁.Perm (A :: Γ) → Λ₂.Perm (dual A :: Δ) →
        ∃ d : Derives (Γ ++ Δ), d.CutFree := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
    intro A hA hgt
    induction hgt using Nat.strongRecOn with
    | _ hgt ihh =>
      intro Λ₁ Λ₂ Γ Δ d₁ d₂ hh cf₁ cf₂ p₁ p₂
      have cutOfLt : ∀ X, formulaSize X < n → CutAbility X := fun X hX Λa Λb Γa Δa x y cfx cfy px py =>
        ihn (formulaSize X) hX X (Nat.le_refl _) (height x) Λa Λb Γa Δa x y (Nat.le_refl _) cfx cfy px py
      cases d₁ with
      | cut _ _ => exact False.elim cf₁
      | @ex Λ₀ _ e q =>
          exact ihh (height e) (by simp only [height] at hh; omega) Λ₀ Λ₂ Γ Δ e d₂ (Nat.le_refl _) cf₁ cf₂
            (q.trans p₁) p₂
      | ax m =>
          have hΓ : Γ.Perm [dual A] := by
            rcases List.mem_cons.1 ((p₁.mem_iff (a := A)).2 List.mem_cons_self) with rfl | hmem'
            · exact p₁.cons_inv.symm
            · obtain rfl : A = .natom m := by simpa using hmem'
              exact (((perm_swap _ _).symm.trans p₁).cons_inv).symm
          have hperm : Λ₂.Perm (Γ ++ Δ) := p₂.trans (by simpa using (hΓ.append_right Δ).symm)
          exact ⟨Derives.ex d₂ hperm, cf₂⟩
      | one =>
          obtain rfl : A = .one := by simpa using (p₁.mem_iff (a := A)).2 List.mem_cons_self
          obtain ⟨d', hd'⟩ := bot_inversion d₂ cf₂ Δ p₂
          have hperm : Δ.Perm (Γ ++ Δ) := by simpa using (p₁.cons_inv.symm.append_right Δ).symm
          exact ⟨Derives.ex d' hperm, hd'⟩
      | @bot Γ₀ e =>
          rcases perm_cons_split p₁ with ⟨rfl, hΓ⟩ | ⟨L', hL', hΓ⟩
          · obtain ⟨d', hd'⟩ := one_cut d₂ cf₂ Δ Γ₀ e cf₁ p₂
            exact ⟨Derives.ex d' (hΓ.append_right Δ), hd'⟩
          · obtain ⟨d', hd'⟩ := ihh (height e) (by simp only [height] at hh; omega) Γ₀ Λ₂ L' Δ e d₂
              (Nat.le_refl _) cf₁ cf₂ hL' p₂
            exact ⟨Derives.ex (Derives.bot d') (hΓ.append_right Δ).symm, hd'⟩
      | @tensor P Q Γ₁ Γ₂ e₁ e₂ =>
          rcases perm_cons_split p₁ with ⟨rfl, hΓ⟩ | ⟨L', hL', hΓ⟩
          · have hszP : formulaSize P < n := by have := formulaSize_pos Q; simp only [formulaSize] at hA; omega
            have hszQ : formulaSize Q < n := by have := formulaSize_pos P; simp only [formulaSize] at hA; omega
            obtain ⟨d', hd'⟩ := tensorCut (cutOfLt P hszP) (cutOfLt Q hszQ) e₁ e₂ cf₁.1 cf₁.2 d₂ cf₂ Δ p₂
            exact ⟨Derives.ex d' (hΓ.append_right Δ), hd'⟩
          · rcases perm_append_cons_split hL' with ⟨Γ₁', hΓ₁, hL⟩ | ⟨Γ₂', hΓ₂, hL⟩
            · obtain ⟨d', hd'⟩ := ihh (height e₁) (by simp only [height] at hh; omega) (P :: Γ₁) Λ₂ (P :: Γ₁') Δ
                e₁ d₂ (Nat.le_refl _) cf₁.1 cf₂ ((hΓ₁.cons P).trans (List.Perm.swap A P Γ₁')) p₂
              have hperm : (Formula.tensor P Q :: ((Γ₁' ++ Δ) ++ Γ₂)).Perm (Γ ++ Δ) :=
                ((perm_append_mid Γ₁' Δ Γ₂).cons _).trans
                  ((((hL.symm.cons _).append_right Δ)).trans (hΓ.symm.append_right Δ))
              exact ⟨Derives.ex (Derives.tensor d' e₂) hperm, hd', cf₁.2⟩
            · obtain ⟨d', hd'⟩ := ihh (height e₂) (by simp only [height] at hh; omega) (Q :: Γ₂) Λ₂ (Q :: Γ₂') Δ
                e₂ d₂ (Nat.le_refl _) cf₁.2 cf₂ ((hΓ₂.cons Q).trans (List.Perm.swap A Q Γ₂')) p₂
              have hperm : (Formula.tensor P Q :: (Γ₁ ++ (Γ₂' ++ Δ))).Perm (Γ ++ Δ) := by
                rw [← List.append_assoc]
                exact (((hL.symm.cons _).append_right Δ)).trans (hΓ.symm.append_right Δ)
              exact ⟨Derives.ex (Derives.tensor e₁ d') hperm, cf₁.1, hd'⟩
      | @par P Q Γ₀ e =>
          rcases perm_cons_split p₁ with ⟨rfl, hΓ⟩ | ⟨L', hL', hΓ⟩
          · have hszP : formulaSize P < n := by have := formulaSize_pos Q; simp only [formulaSize] at hA; omega
            have hszQ : formulaSize Q < n := by have := formulaSize_pos P; simp only [formulaSize] at hA; omega
            obtain ⟨d', hd'⟩ := parCut (cutOfLt P hszP) (cutOfLt Q hszQ) e cf₁ d₂ cf₂ Δ p₂
            exact ⟨Derives.ex d' (hΓ.append_right Δ), hd'⟩
          · obtain ⟨d', hd'⟩ := ihh (height e) (by simp only [height] at hh; omega) (P :: Q :: Γ₀) Λ₂
              (P :: Q :: L') Δ e d₂ (Nat.le_refl _) cf₁ cf₂ (perm_pull2 hL') p₂
            exact ⟨Derives.ex (Derives.par d') (hΓ.append_right Δ).symm, hd'⟩

/-- Cut is admissible on every formula. -/
theorem cutAbility (A : Formula) : CutAbility A := fun Λ₁ Λ₂ Γ Δ x y cfx cfy px py =>
  cutAdmissible (formulaSize A) A (Nat.le_refl _) (height x) Λ₁ Λ₂ Γ Δ x y (Nat.le_refl _) cfx cfy px py

/-- **Hauptsatz.** Every derivation has a cut-free derivation of the same
sequent. -/
theorem hauptsatz : ∀ {Γ : List Formula}, Derives Γ →
    ∃ d' : Derives Γ, d'.CutFree := by
  intro Γ d
  induction d with
  | ax n => exact ⟨Derives.ax n, trivial⟩
  | one => exact ⟨Derives.one, trivial⟩
  | bot _ ih => obtain ⟨e', he⟩ := ih; exact ⟨Derives.bot e', he⟩
  | tensor _ _ ih₁ ih₂ => obtain ⟨a, ha⟩ := ih₁; obtain ⟨b, hb⟩ := ih₂; exact ⟨Derives.tensor a b, ha, hb⟩
  | par _ ih => obtain ⟨e', he⟩ := ih; exact ⟨Derives.par e', he⟩
  | @cut A _ _ _ _ ih₁ ih₂ =>
      obtain ⟨a, ha⟩ := ih₁; obtain ⟨b, hb⟩ := ih₂
      exact cutAbility A _ _ _ _ a b ha hb (List.Perm.refl _) (List.Perm.refl _)
  | ex _ q ih => obtain ⟨e', he⟩ := ih; exact ⟨Derives.ex e' q, he⟩

/-! ## Worked identity cut -/

def axSwap : Derives [.natom 0, .atom 0] :=
  Derives.ex (Derives.ax 0) (List.Perm.swap (Formula.natom 0) (Formula.atom 0) [])

/-- Cut of an axiom against its swap. Result sequent is `[natom 0, atom 0]`. -/
def idCut : Derives [.natom 0, .atom 0] :=
  Derives.cut (A := .atom 0) (Derives.ax 0) axSwap

theorem idCut_forgets : forget idCut = .cut (.atom 0) (.ax 0) (.ax 0) := by
  simp [idCut, axSwap, forget]

theorem idCut_is_redex : CutStep (.cut (.atom 0) (.ax 0) (.ax 0)) (.ax 0) :=
  CutStep.axLeft 0 (.ax 0)

theorem idCut_not_cutFree : ¬ Derives.CutFree idCut := fun h => h

/-! ## Identity expansion: `⊢ A, A⊥` for every formula -/

def identity : (A : Formula) → Derives [A, dual A]
  | .atom n => Derives.ax n
  | .natom n => Derives.ex (Derives.ax n) (perm_swap (.atom n) (.natom n))
  | .one => Derives.ex (Derives.bot Derives.one) (perm_swap .bot .one)
  | .bot => Derives.bot Derives.one
  | .tensor A B =>
      Derives.ex
        (Derives.par (A := dual A) (B := dual B)
          (Derives.ex (Derives.tensor (A := A) (B := B) (identity A) (identity B))
            (perm_cycle3 (.tensor A B) (dual A) (dual B))))
        (perm_swap (.par (dual A) (dual B)) (.tensor A B))
  | .par A B =>
      Derives.par (A := A) (B := B)
        (Derives.ex
          (Derives.tensor (A := dual A) (B := dual B)
            (Derives.ex (identity A) (perm_swap A (dual A)))
            (Derives.ex (identity B) (perm_swap B (dual B))))
          (perm_cycle3 (.tensor (dual A) (dual B)) A B))

theorem identity_atom : forget (identity (.atom 0)) = .ax 0 := rfl

/-- Identity expansion never introduces a cut. -/
theorem identity_is_cutFree (A : Formula) : (identity A).CutFree := by
  induction A with
  | tensor _ _ ihA ihB | par _ _ ihA ihB => exact ⟨ihA, ihB⟩
  | _ => trivial

/-! ## Identity is admissible as a cut -/

/-- Cutting `identity A` (`⊢ A, A⊥`) against `⊢ A⊥, Δ` on `A` returns
`⊢ A⊥, Δ`. That is the right premise, so cut-elimination of this cut is
`hauptsatz` of that premise; the identity expansion is not used. -/
theorem identity_cut_admissible (A : Formula) {Δ : List Formula}
    (d : Derives (dual A :: Δ)) :
    ∃ d' : Derives (dual A :: Δ), d'.CutFree :=
  hauptsatz d

/-- The useful identity cut: `⊢ A, Γ` against `identity (A⊥)` returns
`⊢ Γ, A`, cut-free. Duality identifies `A⊥⊥` with `A`. -/
theorem identity_cut_admissible_swap (A : Formula) {Γ : List Formula}
    (d : Derives (A :: Γ)) :
    ∃ d' : Derives (Γ ++ [A]), d'.CutFree := by
  have h := hauptsatz (Derives.cut (A := A) d (identity (dual A)))
  rwa [dual_involutive] at h

/-! ## A principal cut that really reduces -/

/-- `⊢ A ⊗ B, A⊥, B⊥` by tensoring two identity expansions. -/
def canaryTensor (A B : Formula) :
    Derives (.tensor A B :: ([dual A] ++ [dual B])) :=
  Derives.tensor (identity A) (identity B)

/-- `⊢ (A ⊗ B)⊥, A ⊗ B`, with the par rule last, so the dual of the cut
formula is introduced principally. -/
def canaryPar (A B : Formula) :
    Derives (dual (.tensor A B) :: [.tensor A B]) :=
  Derives.par (A := dual A) (B := dual B)
    (Derives.ex (canaryTensor A B) (perm_cycle3 (.tensor A B) (dual A) (dual B)))

/-- A typed cut whose premises introduce the cut formula and its dual
principally: a genuine tensor/par redex, not an axiom cut. -/
def canaryCut (A B : Formula) :
    Derives (([dual A] ++ [dual B]) ++ [.tensor A B]) :=
  Derives.cut (A := .tensor A B) (canaryTensor A B) (canaryPar A B)

theorem canaryCut_not_cutFree (A B : Formula) : ¬ (canaryCut A B).CutFree := fun h => h

theorem canaryCut_reduces (A B : Formula) :
    CutStep (forget (canaryCut A B))
      (.cut A (forget (identity A))
        (.cut B (forget (identity B))
          (.tensorIntro (forget (identity A)) (forget (identity B))))) := by
  simpa [canaryCut, canaryTensor, canaryPar, forget] using
    CutStep.tensorPar A B (forget (identity A)) (forget (identity B))
      (Proof.tensorIntro (forget (identity A)) (forget (identity B)))

theorem canaryCut_hauptsatz (A B : Formula) :
    ∃ d' : Derives (([dual A] ++ [dual B]) ++ [.tensor A B]), d'.CutFree :=
  hauptsatz (canaryCut A B)

/-- The dual principal step fires too: a par against a tensor. -/
theorem parTensor_example :
    CutStep
      (.cut (.par (.atom 0) (.atom 1)) (.parIntro (.ax 0))
        (.tensorIntro (.ax 0) (.ax 1)))
      (.cut (.atom 1) (.cut (.atom 0) (.ax 0) (.ax 0)) (.ax 1)) :=
  CutStep.parTensor (.atom 0) (.atom 1) (.ax 0) (.ax 0) (.ax 1)

/-- The unit steps are symmetric as well. -/
theorem botOne_example :
    CutStep (.cut .bot (.botIntro (.ax 0)) .oneIntro) (.ax 0) :=
  CutStep.botOne (.ax 0)

#print axioms dual_involutive
#print axioms mllEq_no_step
#print axioms forget_cutFree
#print axioms cutStep_decreases
#print axioms idCut_is_redex
#print axioms identity
#print axioms identity_is_cutFree
#print axioms bot_inversion
#print axioms one_cut
#print axioms tensorCut
#print axioms parCut
#print axioms cutAdmissible
#print axioms hauptsatz
#print axioms identity_cut_admissible
#print axioms identity_cut_admissible_swap
#print axioms canaryCut_reduces

end Mettapedia.GSLT.Logic.PropositionalMLL
