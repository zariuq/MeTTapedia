module

public import Mettapedia.Languages.Micromath.LeanModel.Model

/-!
# Substitution pushes always succeed on translatable expressions

`Pushes e` says that every constant of `e` is in the table, without universe
levels, with a closedness proof for every substitution, and that every sort of
`e` has a closed level: `Prop`, or a sort the dump defines. On such expressions the
translation and the substitution pushes of `Model` (`closedPush`, and `push`
with its cases `shiftPush` and `instPush`) always return a result, and `Pushes`
is preserved by weakening and instantiation.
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

/-- A substitution is pushed through every translatable expression, if its arguments can be weakened. -/
theorem push_isSome (S : Substitution L T L.noPoly none) (weak : ∀ a ∈ S.args, ∀ j, (a.weakened j).isSome) :
    (e : VExpr) → (j : Nat) → L.Pushes T e → (L.push T L.noPoly S e j).isSome
  | .bvar i, j, _ => by
    unfold push
    split
    · rfl
    · split
      · rw [Option.isSome_map]; exact weak _ (List.getElem_mem _) j
      · rfl
  | .sort l, j, ⟨n, hn, hu⟩ => by
    unfold push
    split
    · rename_i n' hn'
      rw [hn] at hn'; cases hn'
      obtain ⟨p, ep⟩ := Option.isSome_iff_exists.mp
        (L.pushSortClosed_isSome T (LevelEnv.at none (j + S.args.length)) (LevelEnv.at none (j + S.shift))
          (ups L.K.V S.term j) hn hu)
      simp only [ep]; rfl
    · rename_i hn'; rw [hn] at hn'; cases hn'
  | .const c [], j, h => by
    unfold push
    obtain ⟨p, ep⟩ := Option.isSome_iff_exists.mp
      (L.pushConst_isSome T (LevelEnv.at none (j + S.args.length)) (ups L.K.V S.term j) h)
    simp only [ep]; rfl
  | .const _ (_ :: _), _, h => h.elim
  | .app f x, j, ⟨hf, hx⟩ => by
    obtain ⟨pf, ef⟩ := Option.isSome_iff_exists.mp (push_isSome S weak f j hf)
    obtain ⟨px, ex⟩ := Option.isSome_iff_exists.mp (push_isSome S weak x j hx)
    simp only [push, ef, ex, Option.bind_eq_bind, Option.bind_some]
    rfl
  | .lam A b, j, ⟨hA, hb⟩ | .forallE A b, j, ⟨hA, hb⟩ => by
    obtain ⟨pA, eA⟩ := Option.isSome_iff_exists.mp (push_isSome S weak A j hA)
    obtain ⟨pb, eb⟩ := Option.isSome_iff_exists.mp (push_isSome S weak b (j+1) hb)
    simp only [push, eA, eb, Option.bind_eq_bind, Option.bind_some]
    rfl

theorem shiftPush_isSome (e : VExpr) (k : Nat) (h : L.Pushes T e) : (L.shiftPush T L.noPoly none e k).isSome := by
  unfold shiftPush
  exact L.push_isSome T _ (fun _ h => absurd h List.not_mem_nil) e k h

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

theorem weakenTerm_isSome {e : VExpr} {eT : Term} (he : tr L.K.V (values T) none e = some eT) (hp : L.Pushes T e) :
    (k : Nat) → (L.weakenTerm T L.noPoly none e eT he k).isSome
  | 0 => rfl
  | k+1 => by
    obtain ⟨r, er⟩ := Option.isSome_iff_exists.mp (weakenTerm_isSome he hp k)
    obtain ⟨p, ep⟩ := Option.isSome_iff_exists.mp (L.shiftPush_isSome T (e.liftN k) 0 (L.pushes_liftN T k e 0 hp))
    have ep' : L.shiftPush T L.noPoly (LevelEnv.at none k) (e.liftN k) 0 = some p := ep
    simp only [weakenTerm, er, ep', Option.bind_eq_bind, Option.bind_some]
    rfl

theorem instPush_isSome {a : VExpr} {aT : Term} (ha : tr L.K.V (values T) none a = some aT) (hp : L.Pushes T a)
    (e : VExpr) (k : Nat) (h : L.Pushes T e) : (L.instPush T L.noPoly none a aT ha e k).isSome := by
  rw [instPush, Option.isSome_map]
  refine L.push_isSome T _ (fun x hx => ?_) e k h
  rw [List.mem_singleton.mp hx]
  exact L.weakenTerm_isSome T ha hp

end Library

end Mettapedia.Languages.Micromath.LeanModel
