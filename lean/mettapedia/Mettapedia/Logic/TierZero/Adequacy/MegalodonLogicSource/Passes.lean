module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Erasure
public import Mettapedia.Logic.HOL.BetaEtaNormalForms

/-!
# A pass of the kernel's normalizer on readings

The kernel normalizes in passes. A pass works from the inside to the outside and contracts beta and eta redexes, also
those of type abstractions. On the reading a pass takes beta and eta steps of the simply typed term, or it takes none
and removes type abstractions, or it finds nothing to contract (`Reads.pass`). In the last case it returns the term as
it is (`pass_stable`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL
open Mettapedia.Logic.HOL.EtaConversion (BetaEtaStep EtaStep)
open ContextualTrinity (BetaStep)

variable {d : Nat} {environment : Environment}

/-! ## Steps -/

/-- Any number of beta and eta steps. -/
abbrev Many {Γ : Ctx (Fin d ⊕ Nat)} {a : Simple d} : STerm environment Γ a → STerm environment Γ a → Prop :=
  Relation.ReflTransGen BetaEtaStep

/-- At least one beta or eta step. -/
abbrev Positive {Γ : Ctx (Fin d ⊕ Nat)} {a : Simple d} : STerm environment Γ a → STerm environment Γ a → Prop :=
  Relation.TransGen BetaEtaStep

/-- A former of terms in which steps can be taken. -/
def Steps {Γ Δ : Ctx (Fin d ⊕ Nat)} {a b : Simple d} (make : STerm environment Γ a → STerm environment Δ b) : Prop :=
  ∀ s s', BetaEtaStep s s' → BetaEtaStep (make s) (make s')

section Formers

variable {Γ : Ctx (Fin d ⊕ Nat)} {a b : Simple d}

private theorem steps_of {Δ : Ctx (Fin d ⊕ Nat)} (make : STerm environment Γ a → STerm environment Δ b)
    (beta : ∀ {s s'}, BetaStep s s' → BetaStep (make s) (make s'))
    (eta : ∀ {s s'}, EtaStep s s' → EtaStep (make s) (make s')) : Steps make := by
  rintro s s' (⟨⟨step⟩⟩ | step)
  · exact Or.inl ⟨beta step⟩
  · exact Or.inr (eta step)

theorem steps_function (r : STerm environment Γ a) : Steps (fun s : STerm environment Γ (a ⇒ b) => .app s r) :=
  steps_of _ (fun h => .appFun r h) (fun h => .appFun r h)

theorem steps_argument (s : STerm environment Γ (a ⇒ b)) : Steps (fun r : STerm environment Γ a => .app s r) :=
  steps_of _ (fun h => .appArg s h) (fun h => .appArg s h)

theorem steps_lam : Steps (fun s : STerm environment (a :: Γ) b => .lam s) :=
  steps_of _ (fun h => .lam h) (fun h => .lam h)

theorem steps_all : Steps (fun s : STerm environment (a :: Γ) .prop => .all s) :=
  steps_of _ (fun h => .all h) (fun h => .all h)

theorem steps_premise (s : STerm environment Γ .prop) : Steps (fun r : STerm environment Γ .prop => .imp r s) :=
  steps_of _ (fun h => .impLeft s h) (fun h => .impLeft s h)

theorem steps_conclusion (r : STerm environment Γ .prop) : Steps (fun s : STerm environment Γ .prop => .imp r s) :=
  steps_of _ (fun h => .impRight r h) (fun h => .impRight r h)

end Formers

/-- `Moves s s' before after stable`: a pass that found the simply typed term `s` and left `s'` has taken steps, or it
has left the simply typed term as it is. In the second case there were `before` type abstractions and are `after`, and
their number has become smaller unless the pass found nothing to do. -/
def Moves {Γ : Ctx (Fin d ⊕ Nat)} {a : Simple d} (s s' : STerm environment Γ a) (before after : Nat)
    (stable : Bool) : Prop :=
  Positive s s' ∨ s = s' ∧ after + (if stable then 0 else 1) ≤ before

namespace Moves

variable {Γ Δ : Ctx (Fin d ⊕ Nat)} {a b c : Simple d} {s s' : STerm environment Γ a} {m n : Nat} {stable : Bool}

theorem many (h : Moves s s' m n stable) : Many s s' := by
  rcases h with some | ⟨rfl, -⟩
  · exact some.to_reflTransGen
  · exact .refl

theorem map {make : STerm environment Γ a → STerm environment Δ b} (steps : Steps make) (h : Moves s s' m n stable) :
    Moves (make s) (make s') m n stable := by
  rcases h with some | ⟨rfl, less⟩
  · exact Or.inl (some.lift make steps)
  · exact Or.inr ⟨rfl, less⟩

/-- Movement in two places. -/
theorem map₂ {make : STerm environment Γ a → STerm environment Γ b → STerm environment Δ c}
    (left : ∀ r, Steps (fun s => make s r)) (right : ∀ s, Steps (fun r => make s r))
    {r r' : STerm environment Γ b} {m' n' : Nat} {stable' : Bool} (one : Moves s s' m n stable)
    (two : Moves r r' m' n' stable') : Moves (make s r) (make s' r') (m + m') (n + n') (stable && stable') := by
  rcases one with one | ⟨rfl, less⟩
  · exact Or.inl ((one.lift _ (left r)).trans_left (two.many.lift _ (right s')))
  · rcases two with two | ⟨rfl, less'⟩
    · exact Or.inl (two.lift _ (right s))
    · refine Or.inr ⟨rfl, ?_⟩
      cases stable <;> cases stable' <;> simp at less less' ⊢ <;> omega

end Moves

/-! ## Type abstractions in a term -/

/-- The number of type abstractions. -/
def lams : Tm → Nat
  | .db _ | .named _ | .prim _ => 0
  | .app f u | .imp f u => lams f + lams u
  | .lam _ b | .all _ b | .typeApp b _ | .typeAll b => lams b
  | .typeLam b => lams b + 1

theorem lams_typeInstantiateAt (n : Nat) (r : Tp) (t : Tm) : lams (Tm.typeInstantiateAt n r t) = lams t := by
  induction t generalizing n with
  | db | named | prim => rfl
  | app _ _ one two | imp _ _ one two => simp only [Tm.typeInstantiateAt, lams, one, two]
  | lam _ _ ih | all _ _ ih | typeApp _ _ ih | typeLam _ ih | typeAll _ ih => simp only [Tm.typeInstantiateAt, lams, ih]

theorem lams_typeDropAt? {c : Nat} {t t' : Tm} (h : Tm.typeDropAt? c t = some t') : lams t' = lams t := by
  induction t generalizing c t' with
  | db | named | prim => cases h; rfl
  | app _ _ one two | imp _ _ one two =>
      simp [Tm.typeDropAt?, Option.bind_eq_some_iff] at h
      obtain ⟨_, first, _, second, rfl⟩ := h
      simp only [lams, one first, two second]
  | lam _ _ ih | all _ _ ih =>
      simp [Tm.typeDropAt?, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, inner, rfl⟩ := h
      simp only [lams, ih inner]
  | typeApp _ _ ih =>
      simp [Tm.typeDropAt?, Option.bind_eq_some_iff] at h
      obtain ⟨_, inner, _, _, rfl⟩ := h
      simp only [lams, ih inner]
  | typeLam _ ih | typeAll _ ih =>
      simp [Tm.typeDropAt?, Option.bind_eq_some_iff] at h
      obtain ⟨_, inner, rfl⟩ := h
      simp only [lams, ih inner]

/-! ## A pass on readings -/

/-- **A pass of the kernel's normalizer, on readings.** -/
theorem Reads.pass {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {S : Stack d} {t : Tm} {a : Simple d}
    {s : STerm environment Γ a} (h : Reads environment σ S t s) :
    ∃ s', Reads environment σ S (Tm.normalizeOne t).1 s' ∧
      Moves s s' (lams t) (lams (Tm.normalizeOne t).1) (Tm.normalizeOne t).2 := by
  induction h with
  | var v => exact ⟨_, .var v, Or.inr ⟨rfl, Nat.le_refl _⟩⟩
  | named c h => exact ⟨_, .named c h, Or.inr ⟨rfl, Nat.le_refl _⟩⟩
  | prim c h => exact ⟨_, .prim c h, Or.inr ⟨rfl, Nat.le_refl _⟩⟩
  | @app _ _ _ f u _ _ s r _ _ ihf ihu =>
      obtain ⟨s', hs, one⟩ := ihf
      obtain ⟨r', hr, two⟩ := ihu
      have both := one.map₂ (make := fun s r => .app s r) steps_function steps_argument two
      simp only [Tm.normalizeOne]
      split
      · rename_i type body same
        rw [same] at hs
        obtain ⟨S', b, c, q, e, -, hq, e'⟩ := hs.lam_inv
        obtain rfl := push_injective e
        cases e'
        exact ⟨HOL.instantiate r' q, hq.instantiate (fills_single hr),
          Or.inl (Relation.TransGen.tail' both.many (Or.inl ⟨.beta q r'⟩))⟩
      · exact ⟨.app s' r', .app hs hr, both⟩
  | @lam _ _ _ _ t _ _ s ht _ ih =>
      obtain ⟨s', hs, one⟩ := ih
      have inner := one.map steps_lam
      simp only [Tm.normalizeOne]
      split
      · rename_i function same
        split
        · rename_i contracted removed
          rw [same] at hs
          obtain ⟨b, g, w, rfl, hg, hw⟩ := hs.app_inv
          obtain ⟨-, v, e, rfl⟩ := hw.db_inv
          cases v with
          | vs v => cases e
          | vz =>
              obtain ⟨g', rfl, hg'⟩ := hg.drop (misses_weaken _ _) removed
              exact ⟨g', hg', Or.inl (Relation.TransGen.tail' inner.many (Or.inr (.eta g')))⟩
        · exact ⟨.lam s', .lam ht hs, inner⟩
      · exact ⟨.lam s', .lam ht hs, inner⟩
  | imp _ _ ihp ihq =>
      obtain ⟨r', hr, one⟩ := ihp
      obtain ⟨s', hs, two⟩ := ihq
      exact ⟨.imp r' s', .imp hr hs, one.map₂ (make := fun r s => .imp r s) steps_premise steps_conclusion two⟩
  | all ht _ ih =>
      obtain ⟨s', hs, one⟩ := ih
      exact ⟨.all s', .all ht hs, one.map steps_all⟩
  | @typeApp _ _ _ f _ _ _ s ht _ ih =>
      obtain ⟨s', hs, one⟩ := ih
      simp only [Tm.normalizeOne]
      split
      · rename_i body same
        rw [same] at hs one
        obtain ⟨b, S', e, hb⟩ := hs.typeLam_inv
        cases e
        refine ⟨s', hb.typeInstantiate (puts_head ht), ?_⟩
        rcases one with some | ⟨e, less⟩
        · exact Or.inl some
        · refine Or.inr ⟨e, ?_⟩
          rw [Tm.typeInstantiate, lams_typeInstantiateAt]
          simp only [lams] at less ⊢
          simp only [Bool.false_eq_true, ite_false]
          omega
      · exact ⟨s', .typeApp ht hs, one⟩
  | @typeLam _ _ _ t _ _ s _ ih =>
      obtain ⟨s', hs, one⟩ := ih
      have inner : Moves s s' (lams t + 1) (lams (Tm.normalizeOne t).1 + 1) (Tm.normalizeOne t).2 := by
        rcases one with some | ⟨e, less⟩
        · exact Or.inl some
        · exact Or.inr ⟨e, by omega⟩
      simp only [Tm.normalizeOne]
      split
      · rename_i function same
        split
        · rename_i contracted removed
          rw [same] at hs one
          obtain ⟨b, hb, hs⟩ := hs.typeApp_inv
          obtain rfl : _ = b := by simpa using hb.var_inv.2
          refine ⟨s', hs.typeDrop (drops_head _ _) removed, ?_⟩
          rcases one with some | ⟨e, less⟩
          · exact Or.inl some
          · refine Or.inr ⟨e, ?_⟩
            rw [lams_typeDropAt? removed]
            simp only [lams] at less ⊢
            simp only [Bool.false_eq_true, ite_false]
            omega
        · exact ⟨s', .typeLam hs, inner⟩
      · exact ⟨s', .typeLam hs, inner⟩

/-- A pass that finds nothing to do leaves the term as it is. -/
theorem pass_stable {t : Tm} (stable : (Tm.normalizeOne t).2 = true) : (Tm.normalizeOne t).1 = t := by
  induction t with
  | db | named | prim => rfl
  | app f u ihf ihu =>
      simp only [Tm.normalizeOne] at stable ⊢
      split at stable
      · cases stable
      · rw [Bool.and_eq_true] at stable
        simp only [ihf stable.1, ihu stable.2]
  | imp p q ihp ihq =>
      simp only [Tm.normalizeOne] at stable ⊢
      rw [Bool.and_eq_true] at stable
      rw [ihp stable.1, ihq stable.2]
  | all _ p ih | typeAll p ih =>
      simp only [Tm.normalizeOne] at stable ⊢
      rw [ih stable]
  | lam τ b ih =>
      simp only [Tm.normalizeOne] at stable ⊢
      split at stable
      · split at stable
        · cases stable
        · simp only [ih stable]
      · simp only [ih stable]
  | typeApp f τ ih =>
      simp only [Tm.normalizeOne] at stable ⊢
      split at stable
      · cases stable
      · simp only [ih stable]
  | typeLam b ih =>
      simp only [Tm.normalizeOne] at stable ⊢
      split at stable
      · split at stable
        · cases stable
        · simp only [ih stable]
      · simp only [ih stable]

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
