module

public import Mettapedia.Machines.TIsa.EquationCompiler.RegionBlocks

/-!
# An issued turn and a pause in the region language

A back edge carries active places. The pause handler publishes all
parameters, in order, and the answer handler writes just the result
slot. Both are programs of the existing scoped region language.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Image

open RegionWords (Store Cmd Run Binding Signal)

variable {n m : Nat} {w : Window} {x : Values} {s : Store n}

inductive Issued (w : Window) (n : Nat) :
    Turn Place Word → Cmd n true → Prop where
  | answer {a e} : 0 < w.size → Formula w n a e →
      Issued w n (.answer a)
        (.seq (.put w.view (.const 0) e) (.ret (.const 0)))
  | back {a c} : Translate w n a c → Issued w n (.back a) c
  | seq {a b c d} : Translate w n (tail := false) a c → Issued w n b d →
    Issued w n (.seq a b) (.seq c d)
  | choose {e p f a b c d} : Test w n e p f → Issued w n a c → Issued w n b d →
    Issued w n (.choose e p a b) (.branch f c d)
  | elsewhere : Issued w n .elsewhere (.ret (.const 2))

def Effect (w : Window) (t : Store n) (signal : Signal true) :
    Result Place Word → Prop
  | .again y => signal = .next ∧ Represents w y t
  | .answer v => signal = .ret .completed 0 ∧ t.heap.get w.view 0 = some v
  | .elsewhere => signal = .ret .completed 2

/-- On every successful checked turn, the region command performs the
same transfers with no extra debit. -/
theorem Issued.exec {a : Turn Place Word} {c : Cmd n true}
    (translation : Issued w n a c) (m : Represents w x s)
    (valid : a.run x ≠ .elsewhere) :
    ∃ t signal, Run Binding.slot c s t signal ∧ Effect w t signal (a.run x) ∧
      t.heap.budget = s.heap.budget ∧ t.heap.spent = s.heap.spent := by
  induction translation generalizing x s with
  | @answer a e present expr =>
    rw [Turn.run] at valid ⊢
    cases eval : a.eval x with
    | none => exact (valid (by rw [eval];rfl)).elim
    | some v =>
      have read := expr.eval m eval
      have put : Run (tail := false) Binding.slot
          (.put w.view (.const 0) e) s {s with heap := save w s.heap 0 v} .next := by
        apply Run.put
        unfold RegionWords.Expr.eval at read
        rw [read]
        exact m.fits.put present v
      exact ⟨_,_,.seq put (.ret rfl),⟨rfl,by
        have atZero := m.fits.readback present v present
        rw [ite_eq_left rfl] at atZero
        exact atZero⟩,rfl,rfl⟩
  | @back b c tc =>
    rw [Turn.run] at valid ⊢
    cases h : b.run x with
    | none => exact (valid (by rw [h];rfl)).elim
    | some y =>
      obtain ⟨u,run,good,budget,spent⟩ := tc.exec m h
      exact ⟨u,_,run,⟨rfl,good⟩,budget,spent⟩
  | @seq a b c d head _ rest =>
    rw [Turn.run] at valid ⊢
    cases h : a.run x with
    | none => exact (valid (by rw [h])).elim
    | some y =>
      obtain ⟨u,start,mu,b1,s1⟩ := head.exec m h
      rw [h] at valid
      obtain ⟨t,z,ending,good,b2,s2⟩ := rest mu valid
      exact ⟨t,z,.seq start ending,good,b2.trans b1,s2.trans s1⟩
  | @choose a p f l r c d test _ _ yes no =>
    rw [Turn.run] at valid ⊢
    cases h : a.eval x with
    | none => exact (valid (by rw [h])).elim
    | some v =>
      obtain ⟨val,read,truth⟩ := test.branch m h
      rw [h] at valid
      cases decide : p v with
      | false =>
        simp only [decide,Bool.false_eq_true,↓reduceIte] at valid ⊢
        obtain ⟨t,z,run,good,b2,s2⟩ := no m valid
        refine ⟨t,z,.branch read ?_,good,b2,s2⟩
        rwa [ite_eq_left (truth.mpr decide)]
      | true =>
        simp only [decide,↓reduceIte] at valid ⊢
        obtain ⟨t,z,run,good,b2,s2⟩ := yes m valid
        refine ⟨t,z,.branch read ?_,good,b2,s2⟩
        rwa [ite_eq_right (show val ≠ 0 from fun eq => by simp [decide] at truth; exact truth eq)]
  | elsewhere => exact (valid rfl).elim

/-- A list of frame stores ending with the pause response. -/
inductive Save (w : Window) (n : Nat) (ρ : Layout (Fin m) Place) :
    List (Fin m) → Cmd n false → Prop where
  | done : Save w n ρ [] (.ret (.const 1))
  | next {e c} {i : Fin m} {more} : i.val < w.size →
    Formula w n (.var (ρ.name i)) e → Save w n ρ more c →
    Save w n ρ (i :: more) (.seq (.put w.view (.const (index i.val)) e) c)

variable {ρ : Layout (Fin m) Place}

theorem Save.stored {xs : List (Fin m)} {cmd : Cmd n false}
    (plan : Save w n ρ xs cmd) (apart : ∀ i j : Fin m, ρ.name i ≠ .frame j.val)
    (cap : m ≤ w.size) (m0 : Represents w x s) :
    ∃ t, Run Binding.slot cmd s t (.ret .completed 1) ∧
      (∀ j : Fin m, t.heap.get w.view (index j.val) =
        if j ∈ xs then some (x (ρ.name j)) else s.heap.get w.view (index j.val)) ∧
      t.heap.budget = s.heap.budget ∧ t.heap.spent = s.heap.spent := by
  induction plan generalizing x s with
  | done => exact ⟨s,.ret rfl,by simp,rfl,rfl⟩
  | @next e c i more within expr _ ih =>
    let v := x (ρ.name i)
    let u : Store n := {s with heap := save w s.heap i.val v}
    have put : Run (tail := false) Binding.slot
        (.put w.view (.const (index i.val)) e) s u .next := by
      apply Run.put
      have read := expr.eval m0 (v := v) rfl
      unfold RegionWords.Expr.eval at read
      rw [read]
      exact m0.fits.put within v
    obtain ⟨t,run,each,budget,spent⟩ := ih (m0.update_frame within v)
    refine ⟨t,.seq put run,?_,budget,spent⟩
    intro j
    rw [each,Function.update_of_ne (apart j i)]
    by_cases mem : j ∈ more
    · simp [mem]
    simp only [mem,↓reduceIte,List.mem_cons,or_false]
    by_cases same : j = i
    · subst j
      rw [m0.fits.readback within v within]
      simp [v]
    · have diff : j.val ≠ i.val := mt Fin.ext same
      have enough : j.val < w.size := by omega
      rw [m0.fits.readback within v enough]
      simp [same,diff]

end Mettapedia.Machines.TIsa.EquationCompiler.Image
