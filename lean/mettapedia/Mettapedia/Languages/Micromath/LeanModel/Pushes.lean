module

public import Mettapedia.Languages.Micromath.LeanModel.Model

/-!
# Substitution pushes always succeed on translatable expressions

`Pushes e` says that every constant of `e` is in the table, without universe
levels, with a closedness proof for every substitution, and that every sort of
`e` has a closed level: `Prop`, or a sort the dump defines. On such expressions the
translation and the three substitution pushes of `Model` (`closedPush`,
`shiftPush`, `instPush`) always return a result, and `Pushes` is preserved by
weakening and instantiation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Micromath.LeanModel

open Terms Term Templates Lean4Lean

namespace Library

variable {base : Facts} (L : Library base) (T : Lean.Name → Option (Const base L.K.V))

/-- A sort the model translates, with substitution through it: a closed level,
above Prop only when the dump defines the sorts and their laws. -/
def SortPushes (l : VLevel) : Prop :=
  ∃ n, levelNat l = some n ∧ (n = 0 ∨ (L.K.V.sorts = true ∧ L.lvl.isSome ∧ L.srt.isSome))

/-- An expression whose constants and sorts the model translates and pushes
substitutions through, without level parameters. -/
def Pushes : VExpr → Prop
  | .bvar _ => True
  | .sort l => L.SortPushes l
  | .const c [] => ∃ en, T c = some en ∧ ∀ S, (en.closed S).isSome
  | .const _ (_ :: _) => False
  | .app f a => Pushes f ∧ Pushes a
  | .lam A b => Pushes A ∧ Pushes b
  | .forallE A b => Pushes A ∧ Pushes b

theorem tr_isSome : (e : VExpr) → L.Pushes T e → (tr L.K.V (values T) none e).isSome
  | .bvar _, _ => rfl
  | .sort l, ⟨n, hn, hu⟩ => by
    rcases hu with h | h
    · subst h; simp [tr, sortTerm, hn]
    · cases n with
      | zero => simp [tr, sortTerm, hn]
      | succ n => simp [tr, sortTerm, hn, h.1]
  | .const c [], ⟨en, h, _⟩ => by simp [tr, h]
  | .const _ (_ :: _), h => h.elim
  | .app f a, ⟨hf, ha⟩ => by
    obtain ⟨_, ef⟩ := Option.isSome_iff_exists.mp (tr_isSome f hf)
    obtain ⟨_, ea⟩ := Option.isSome_iff_exists.mp (tr_isSome a ha)
    simp [tr, ef, ea]
  | .lam A b, ⟨hA, hb⟩ => by
    obtain ⟨_, eA⟩ := Option.isSome_iff_exists.mp (tr_isSome A hA)
    obtain ⟨_, eb⟩ := Option.isSome_iff_exists.mp (tr_isSome b hb)
    simp [tr, eA, eb]
  | .forallE A b, ⟨hA, hb⟩ => by
    obtain ⟨_, eA⟩ := Option.isSome_iff_exists.mp (tr_isSome A hA)
    obtain ⟨_, eb⟩ := Option.isSome_iff_exists.mp (tr_isSome b hb)
    simp [tr, eA, eb]

theorem pushSortClosed_isSome {l : VLevel} (ρ ρ' : Option LevelEnv) (S : Term) {n : Nat} (hn : levelNat l = some n)
    (h : n = 0 ∨ (L.K.V.sorts = true ∧ L.lvl.isSome ∧ L.srt.isSome)) :
    (L.pushSortClosed T L.noPoly ρ ρ' l S n hn).isSome := by
  cases n with
  | zero => rfl
  | succ n =>
    rcases h with h | ⟨hs, hl, hr⟩
    · cases h
    · obtain ⟨Lv, eLv⟩ := Option.isSome_iff_exists.mp hl
      obtain ⟨Sr, eSr⟩ := Option.isSome_iff_exists.mp hr
      simp [pushSortClosed, hs, eLv, eSr]

theorem pushConst_isSome {c : Lean.Name} (ρ : Option LevelEnv) (S : Term)
    (h : ∃ en, T c = some en ∧ ∀ S, (en.closed S).isSome) :
    (L.pushConst T L.noPoly ρ c S).isSome := by
  obtain ⟨en, hT, hcl⟩ := h
  obtain ⟨ev, hev⟩ := Option.isSome_iff_exists.mp (hcl S)
  unfold pushConst
  split
  · rename_i h'; rw [hT] at h'; cases h'
  · rename_i en' h'
    rw [hT] at h'
    cases h'
    simp [hev]

theorem closedPush_isSome (S : Term) : (e : VExpr) → (k : Nat) → L.Pushes T e → e.ClosedN k →
    (L.closedPush T L.noPoly S e k).isSome
  | .bvar i, k, _, hc => by simp [closedPush, show i < k from hc]
  | .sort l, _, ⟨n, hn, hu⟩, _ => by
    unfold closedPush
    split
    · rename_i n' hn'
      rw [hn] at hn'; cases hn'
      exact L.pushSortClosed_isSome T _ _ _ _ hu
    · rename_i hn'; rw [hn] at hn'; cases hn'
  | .const c [], _, h, _ => L.pushConst_isSome T _ _ h
  | .const _ (_ :: _), _, h, _ => h.elim
  | .app f x, k, ⟨hf, hx⟩, ⟨cf, cx⟩ => by
    obtain ⟨pf, ef⟩ := Option.isSome_iff_exists.mp (closedPush_isSome S f k hf cf)
    obtain ⟨px, ex⟩ := Option.isSome_iff_exists.mp (closedPush_isSome S x k hx cx)
    simp only [closedPush, ef, ex, Option.bind_eq_bind, Option.bind_some]
    rfl
  | .lam A b, k, ⟨hA, hb⟩, ⟨cA, cb⟩ => by
    obtain ⟨pA, eA⟩ := Option.isSome_iff_exists.mp (closedPush_isSome S A k hA cA)
    obtain ⟨pb, eb⟩ := Option.isSome_iff_exists.mp (closedPush_isSome S b (k+1) hb cb)
    simp [closedPush, eA, eb]
  | .forallE A b, k, ⟨hA, hb⟩, ⟨cA, cb⟩ => by
    obtain ⟨pA, eA⟩ := Option.isSome_iff_exists.mp (closedPush_isSome S A k hA cA)
    obtain ⟨pb, eb⟩ := Option.isSome_iff_exists.mp (closedPush_isSome S b (k+1) hb cb)
    simp [closedPush, eA, eb]

theorem shiftPush_isSome : (e : VExpr) → (k : Nat) → L.Pushes T e → (L.shiftPush T L.noPoly none e k).isSome
  | .bvar i, k, _ => by unfold shiftPush; split <;> rfl
  | .sort l, k, ⟨n, hn, hu⟩ => by
    unfold shiftPush
    split
    · rename_i n' hn'
      rw [hn] at hn'; cases hn'
      obtain ⟨p, ep⟩ := Option.isSome_iff_exists.mp
        (L.pushSortClosed_isSome T none none (ups L.K.V (tail L.K.V) k) hn hu)
      simp [ep]
    · rename_i hn'; rw [hn] at hn'; cases hn'
  | .const c [], k, h => by
    unfold shiftPush
    obtain ⟨p, ep⟩ := Option.isSome_iff_exists.mp
      (L.pushConst_isSome T none (ups L.K.V (tail L.K.V) k) h)
    simp [ep]
  | .const _ (_ :: _), _, h => h.elim
  | .app f x, k, ⟨hf, hx⟩ => by
    obtain ⟨pf, ef⟩ := Option.isSome_iff_exists.mp (shiftPush_isSome f k hf)
    obtain ⟨px, ex⟩ := Option.isSome_iff_exists.mp (shiftPush_isSome x k hx)
    simp only [shiftPush, ef, ex, Option.bind_eq_bind, Option.bind_some]
    rfl
  | .lam A b, k, ⟨hA, hb⟩ => by
    obtain ⟨pA, eA⟩ := Option.isSome_iff_exists.mp (shiftPush_isSome A k hA)
    obtain ⟨pb, eb⟩ := Option.isSome_iff_exists.mp (shiftPush_isSome b (k+1) hb)
    simp only [shiftPush, eA, eb, Option.bind_eq_bind, Option.bind_some]
    rfl
  | .forallE A b, k, ⟨hA, hb⟩ => by
    obtain ⟨pA, eA⟩ := Option.isSome_iff_exists.mp (shiftPush_isSome A k hA)
    obtain ⟨pb, eb⟩ := Option.isSome_iff_exists.mp (shiftPush_isSome b (k+1) hb)
    simp only [shiftPush, eA, eb, Option.bind_eq_bind, Option.bind_some]
    rfl

/-- Weakening keeps an expression translatable. -/
theorem pushes_liftN (n : Nat) : (e : VExpr) → (k : Nat) → L.Pushes T e → L.Pushes T (e.liftN n k)
  | .bvar _, _, _ => trivial
  | .sort _, _, h => h
  | .const _ [], _, h => h
  | .const _ (_ :: _), _, h => h.elim
  | .app f a, k, ⟨hf, ha⟩ => ⟨pushes_liftN n f k hf, pushes_liftN n a k ha⟩
  | .lam A b, k, ⟨hA, hb⟩ => ⟨pushes_liftN n A k hA, pushes_liftN n b (k+1) hb⟩
  | .forallE A b, k, ⟨hA, hb⟩ => ⟨pushes_liftN n A k hA, pushes_liftN n b (k+1) hb⟩

/-- Instantiation keeps an expression translatable. -/
theorem pushes_inst {a : VExpr} (ha : L.Pushes T a) : (e : VExpr) → (k : Nat) → L.Pushes T e →
    L.Pushes T (e.inst a k)
  | .bvar i, k, _ => by
    simp only [VExpr.inst, VExpr.instVar]
    split
    · trivial
    · split
      · exact L.pushes_liftN T k a 0 ha
      · trivial
  | .sort _, _, h => h
  | .const _ [], _, h => h
  | .const _ (_ :: _), _, h => h.elim
  | .app f x, k, ⟨hf, hx⟩ => ⟨pushes_inst ha f k hf, pushes_inst ha x k hx⟩
  | .lam A b, k, ⟨hA, hb⟩ => ⟨pushes_inst ha A k hA, pushes_inst ha b (k+1) hb⟩
  | .forallE A b, k, ⟨hA, hb⟩ => ⟨pushes_inst ha A k hA, pushes_inst ha b (k+1) hb⟩

variable {a : VExpr} {aT : Term} (ha : tr L.K.V (values T) none a = some aT)

theorem instHead_isSome (hp : L.Pushes T a) : (k : Nat) → (L.instHead T L.noPoly none a aT ha k).isSome
  | 0 => rfl
  | k+1 => by
    obtain ⟨p, ep⟩ := Option.isSome_iff_exists.mp (instHead_isSome hp k)
    obtain ⟨q, eq⟩ := Option.isSome_iff_exists.mp (L.shiftPush_isSome T (a.liftN k) 0 (L.pushes_liftN T k a 0 hp))
    have eq' : L.shiftPush T L.noPoly (LevelEnv.at none k) (a.liftN k) 0 = some q := eq
    simp only [instHead, ep, eq', Option.bind_eq_bind, Option.bind_some]
    rfl

theorem instPush_isSome (hp : L.Pushes T a) : (e : VExpr) → (k : Nat) → L.Pushes T e →
    (L.instPush T L.noPoly none a aT ha e k).isSome
  | .bvar i, k, _ => by
    unfold instPush
    split
    · rfl
    · split
      · rename_i h1 h2
        subst h2
        obtain ⟨p, ep⟩ := Option.isSome_iff_exists.mp (L.instHead_isSome T ha hp i)
        simp only [ep, Option.bind_eq_bind, Option.bind_some]
        rfl
      · rfl
  | .sort l, k, ⟨n, hn, hu⟩ => by
    unfold instPush
    split
    · rename_i n' hn'
      rw [hn] at hn'; cases hn'
      obtain ⟨p, ep⟩ := Option.isSome_iff_exists.mp
        (L.pushSortClosed_isSome T none none (ups L.K.V (pair L.K.V aT (ctxId L.K.V)) k) hn hu)
      simp [ep]
    · rename_i hn'; rw [hn] at hn'; cases hn'
  | .const c [], k, h => by
    unfold instPush
    obtain ⟨p, ep⟩ := Option.isSome_iff_exists.mp
      (L.pushConst_isSome T none (ups L.K.V (pair L.K.V aT (ctxId L.K.V)) k) h)
    simp [ep]
  | .const _ (_ :: _), _, h => h.elim
  | .app f x, k, ⟨hf, hx⟩ => by
    obtain ⟨pf, ef⟩ := Option.isSome_iff_exists.mp (instPush_isSome hp f k hf)
    obtain ⟨px, ex⟩ := Option.isSome_iff_exists.mp (instPush_isSome hp x k hx)
    simp only [instPush, ef, ex, Option.bind_eq_bind, Option.bind_some]
    rfl
  | .lam A b, k, ⟨hA, hb⟩ => by
    obtain ⟨pA, eA⟩ := Option.isSome_iff_exists.mp (instPush_isSome hp A k hA)
    obtain ⟨pb, eb⟩ := Option.isSome_iff_exists.mp (instPush_isSome hp b (k+1) hb)
    simp only [instPush, eA, eb, Option.bind_eq_bind, Option.bind_some]
    rfl
  | .forallE A b, k, ⟨hA, hb⟩ => by
    obtain ⟨pA, eA⟩ := Option.isSome_iff_exists.mp (instPush_isSome hp A k hA)
    obtain ⟨pb, eb⟩ := Option.isSome_iff_exists.mp (instPush_isSome hp b (k+1) hb)
    simp only [instPush, eA, eb, Option.bind_eq_bind, Option.bind_some]
    rfl

end Library

end Mettapedia.Languages.Micromath.LeanModel
