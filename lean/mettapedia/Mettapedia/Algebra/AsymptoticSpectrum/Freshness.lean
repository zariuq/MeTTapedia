module

public import Mettapedia.Algebra.AsymptoticSpectrum.Spectrum

/-!
# The price of freshness: name restriction as a shared label

In a name-passing calculus a restricted name `ν x` is known to the processes in its scope. Place the processes at
parties: the **name table** (`nameTable`) records which parties hold which names. Each party holds one value per
name, out of `q`; the parties that hold a name share its value, as a label (`sharedLabel`), and the others hold `0`.
A fresh name is a shared label of `q` values, so `log q` is its entropy; a name every party can construct, such as
a quoted process in the ρ-calculus, is a constant label that needs no sharing (`constLabel`).

**Scope extrusion** sends a name to a party outside its scope. Over a wire between sender and receiver (itself a
shared label of two parties) it is a restriction: local maps take the old name table, together with the wire, to
the new one (`nameTable_extrude_eq_restrict`). The receiver writes the wire's value into its copy of the name, and the
sender checks that the wire carries the name's value, which consumes the wire. So no spectral point can rise by
more than the wire's value at a step (`value_extrude_le`), and along any run of extrusions from fresh names
(`value_nameTable_run_le`):

* **making a fresh name known to the parties `S` costs at least the price of the label shared by `S`**
  (`value_sharedLabel_le_prod_wires`): at every spectral point, the wires used multiply to at least the shared
  label's value. With the Euclidean prices of the asymptotic spectrum, a `q`-valued name shared by `S` costs the
  mean width of `S` times `log q`, so the wires must have total length at least that;
* **knowing a constant name is free** (`value_constLabel_le_one`): it is a restriction of the unit table.

Reflection makes knowing a name free; fresh correlation is what costs.
-/


@[expose] public section

namespace Mettapedia.Algebra.AsymptoticSpectrum

open Finset

section NameTables

variable {R : Type*} [CommSemiring R] {J : Type} [Fintype J] [DecidableEq J]
  {N : Type} [Fintype N] [DecidableEq N] {q : ℕ} [NeZero q]

/-- The table of name knowledge: each party holds one value per name; the parties that hold a name share its value,
and every other party holds `0`. It is the tensor product, over the names, of their shared labels. -/
def nameTable (holders : N → Finset J) (q : ℕ) [NeZero q] : Table R (fun _ : J => N → Fin q) :=
  fun v => ∏ x, if (∀ i ∈ holders x, ∀ j ∈ holders x, v i x = v j x) ∧ ∀ j, j ∉ holders x → v j x = 0 then 1 else 0

/-- Party `r` receives the name `x`. -/
def extrude (holders : N → Finset J) (x : N) (r : J) : N → Finset J :=
  Function.update holders x (insert r (holders x))

/-- The local maps of one extrusion of `x` from `s` to `r`. The receiver writes the wire's value into its copy of
`x`; the sender checks that the wire carries `x`'s value; every other party checks that its end of the wire is
empty. -/
def extrusionMaps (x : N) (s r : J) : ∀ _ : J, (N → Fin q) → ((N → Fin q) × Fin q) → R :=
  fun j u p =>
    if j = r then (if u = Function.update p.1 x p.2 ∧ p.1 x = 0 then 1 else 0)
    else if j = s then (if u = p.1 ∧ p.2 = p.1 x then 1 else 0)
    else (if u = p.1 ∧ p.2 = 0 then 1 else 0)

omit [Fintype N] in
private theorem ite_one_zero_ne_zero {P : Prop} [Decidable P] (h : (if P then (1 : R) else 0) ≠ 0) : P := by
  by_contra hP
  exact h (by simp [hP])

/-- **Scope extrusion is a restriction.** When a holder `s` of the name `x` sends it to a party `r` outside its
scope, over the wire between `s` and `r`, the new name table is obtained by local maps from the old one together with
the wire. -/
theorem nameTable_extrude_eq_restrict (holders : N → Finset J) {x : N} {s r : J} (hs : s ∈ holders x)
    (hr : r ∉ holders x) :
    nameTable (R := R) (extrude holders x r) q =
      restrict (extrusionMaps x s r) (tensor (nameTable holders q) (sharedLabel {s, r} q)) := by
  have hsr : s ≠ r := fun h => hr (h ▸ hs)
  funext u
  let p₀ : (j : J) → (N → Fin q) × Fin q := fun j =>
    if j = r then (Function.update (u r) x 0, u r x) else if j = s then (u s, u s x) else (u j, 0)
  unfold restrict
  rw [Finset.sum_eq_single p₀]
  · have hM : ∏ j, extrusionMaps (R := R) x s r j (u j) (p₀ j) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      by_cases hjr : j = r
      · subst hjr
        simp [extrusionMaps, p₀]
      · by_cases hjs : j = s
        · subst hjs
          simp [extrusionMaps, p₀, hjr]
        · simp [extrusionMaps, p₀, hjr, hjs]
    rw [hM, one_mul]
    -- the old name table and the wire at the preimage
    have hfst : ∀ j y, (p₀ j).1 y = if j = r ∧ y = x then 0 else u j y := by
      intro j y
      by_cases hjr : j = r
      · subst hjr
        by_cases hy : y = x
        · subst hy; simp [p₀]
        · simp [p₀, hy]
      · by_cases hjs : j = s
        · subst hjs; simp [p₀, hjr]
        · simp [p₀, hjr, hjs]
    have hsnd : ∀ j, (p₀ j).2 = if j = r then u r x else if j = s then u s x else 0 := by
      intro j
      by_cases hjr : j = r
      · subst hjr; simp [p₀]
      · by_cases hjs : j = s
        · subst hjs; simp [p₀, hjr]
        · simp [p₀, hjr, hjs]
    simp only [tensor, nameTable, sharedLabel]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x), ← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
    have hrest : ∀ y ∈ (Finset.univ : Finset N).erase x,
        (if (∀ i ∈ extrude holders x r y, ∀ j ∈ extrude holders x r y, u i y = u j y) ∧
            ∀ j, j ∉ extrude holders x r y → u j y = 0 then (1 : R) else 0) =
        (if (∀ i ∈ holders y, ∀ j ∈ holders y, (p₀ i).1 y = (p₀ j).1 y) ∧
            ∀ j, j ∉ holders y → (p₀ j).1 y = 0 then (1 : R) else 0) := by
      intro y hy
      have hyx : y ≠ x := Finset.ne_of_mem_erase hy
      have hext : extrude holders x r y = holders y := Function.update_of_ne hyx _ _
      simp only [hext, hfst, hyx, and_false, ite_false]
    rw [Finset.prod_congr rfl hrest, mul_right_comm]
    congr 1
    have hextx : extrude holders x r x = insert r (holders x) := Function.update_self _ _ _
    rw [hextx, ite_zero_mul_ite_zero, one_mul]
    congr 1
    apply propext
    simp only [hfst, hsnd, and_true, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hagree, hout⟩
      refine ⟨⟨fun i hi j hj => ?_, fun j hj => ?_⟩, ⟨fun i hi j hj => ?_, fun j hj => ?_⟩⟩
      · have hir : i ≠ r := fun h => hr (h ▸ hi)
        have hjr : j ≠ r := fun h => hr (h ▸ hj)
        simp only [hir, hjr, ite_false]
        exact hagree i (Or.inr hi) j (Or.inr hj)
      · by_cases hjr : j = r
        · simp [hjr]
        · simp only [hjr, ite_false]
          exact hout j (by tauto)
      · have hsr' : u s x = u r x := hagree s (Or.inr hs) r (Or.inl rfl)
        rcases hi with hi | hi <;> rcases hj with hj | hj <;> simp [hi, hj, hsr, hsr']
      · push Not at hj
        simp [hj.1, hj.2]
    · rintro ⟨⟨hagree, hout⟩, ⟨hwire, -⟩⟩
      have hsr' : u s x = u r x := by
        have := hwire s (Or.inl rfl) r (Or.inr rfl)
        simpa [hsr, hsr.symm] using this
      have hag : ∀ i ∈ holders x, ∀ j ∈ holders x, u i x = u j x := by
        intro i hi j hj
        have hir : i ≠ r := fun h => hr (h ▸ hi)
        have hjr : j ≠ r := fun h => hr (h ▸ hj)
        simpa [hir, hjr] using hagree i hi j hj
      refine ⟨fun i hi j hj => ?_, fun j hj => ?_⟩
      · rcases hi with rfl | hi <;> rcases hj with rfl | hj
        · rfl
        · exact hsr'.symm.trans (hag s hs j hj)
        · exact (hag i hi s hs).trans hsr'
        · exact hag i hi j hj
      · push Not at hj
        have := hout j hj.2
        simpa [hj.1] using this
  · intro p _ hp
    have hprod : ∏ j, extrusionMaps (R := R) x s r j (u j) (p j) = 0 := by
      by_contra hne
      apply hp
      have hfac : ∀ j, extrusionMaps (R := R) x s r j (u j) (p j) ≠ 0 :=
        fun j h0 => hne (Finset.prod_eq_zero (Finset.mem_univ j) h0)
      funext j
      have hj := hfac j
      by_cases hjr : j = r
      · subst hjr
        simp only [extrusionMaps, ite_true] at hj
        obtain ⟨hu, h0⟩ := ite_one_zero_ne_zero hj
        simp only [p₀, ite_true]
        refine Prod.ext ?_ ?_
        · rw [hu, Function.update_idem]
          funext y
          by_cases hy : y = x
          · subst hy; simp [h0]
          · simp [Function.update_of_ne hy]
        · simp [hu]
      · by_cases hjs : j = s
        · subst hjs
          simp only [extrusionMaps, hjr, ite_false, ite_true] at hj
          obtain ⟨hu, hw⟩ := ite_one_zero_ne_zero hj
          simp only [p₀, hjr, ite_false, ite_true]
          exact Prod.ext hu.symm (by rw [hw, hu])
        · simp only [extrusionMaps, hjr, hjs, ite_false] at hj
          obtain ⟨hu, hw⟩ := ite_one_zero_ne_zero hj
          simp only [p₀, hjr, hjs, ite_false]
          exact Prod.ext hu.symm hw
    rw [hprod, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Fresh names: each name is held only by the party that created it. -/
def freshHolders (creator : N → J) : N → Finset J := fun x => {creator x}

omit [DecidableEq N] in
/-- **Fresh names are local.** The name table of fresh names is a product of one local table per party: a
restriction of the unit table. -/
theorem nameTable_fresh_eq_restrict (creator : N → J) :
    nameTable (R := R) (freshHolders creator) q =
      restrict (fun j (v : N → Fin q) (_ : Unit) => ∏ x, if j = creator x ∨ v x = 0 then (1 : R) else 0)
        unitTable := by
  funext v
  simp only [restrict, unitTable, mul_one, Finset.univ_unique, Finset.sum_singleton, nameTable, freshHolders,
    Finset.mem_singleton]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · rintro ⟨-, h⟩ j -
    by_cases hj : j = creator x
    · exact Or.inl hj
    · exact Or.inr (h j hj)
  · intro h
    refine ⟨fun i hi j hj => by rw [hi, hj], fun j hj => ?_⟩
    rcases h j (Finset.mem_univ j) with h' | h'
    · exact absurd h' hj
    · exact h'

/-- A constant label: the parties of `S` hold the fixed value `c` and every other party `0`. A public name gives
such a label; in the ρ-calculus a quoted process is one, since every party can construct it. -/
def constLabel (S : Finset J) (c : Fin q) : Table R (fun _ : J => Fin q) :=
  fun v => if (∀ j ∈ S, v j = c) ∧ ∀ j, j ∉ S → v j = 0 then 1 else 0

/-- A constant label is a restriction of the unit table: every party sets its own value. -/
theorem constLabel_eq_restrict (S : Finset J) (c : Fin q) :
    constLabel (R := R) S c =
      restrict (fun j (v : Fin q) (_ : Unit) => if (j ∈ S → v = c) ∧ (j ∉ S → v = 0) then (1 : R) else 0)
        unitTable := by
  funext v
  simp only [restrict, unitTable, mul_one, Finset.univ_unique, Finset.sum_singleton, constLabel]
  rw [Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩ j -
    exact ⟨h1 j, h2 j⟩
  · intro h
    exact ⟨fun j hj => (h j (Finset.mem_univ j)).1 hj, fun j hj => (h j (Finset.mem_univ j)).2 hj⟩

/-- **A label shared by `S` is a restriction of any name table in which the parties of `S` hold a common name.**
Every party keeps only its value of that name; the parties outside `S` drop theirs. -/
theorem sharedLabel_restricts_nameTable (holders : N → Finset J) {x : N} {S : Finset J} (hS : S.Nonempty)
    (hSx : S ⊆ holders x) :
    Restricts (sharedLabel (R := R) S q) (nameTable holders q) := by
  classical
  unfold Restricts
  refine ⟨(fun j (a : Fin q) (v : N → Fin q) =>
    if (if j ∈ S then a = v x else a = 0) ∧ ∀ y, y ≠ x → v y = 0 then (1 : R) else 0 :
      ∀ _ : J, Fin q → (N → Fin q) → R), ?_⟩
  funext a
  obtain ⟨s₀, hs₀⟩ := hS
  simp only [restrict, sharedLabel]
  -- a contributing joint value keeps the conditions of the maps and of the name table
  have extract : ∀ v : (j : J) → N → Fin q,
      (∏ j, if (if j ∈ S then a j = v j x else a j = 0) ∧ ∀ y, y ≠ x → v j y = 0 then (1 : R) else 0) *
        nameTable (R := R) holders q v ≠ 0 →
      (∀ j, (if j ∈ S then a j = v j x else a j = 0) ∧ ∀ y, y ≠ x → v j y = 0) ∧
        (∀ i ∈ holders x, ∀ j ∈ holders x, v i x = v j x) ∧ ∀ j, j ∉ holders x → v j x = 0 := by
    intro v hne
    refine ⟨fun j => ite_one_zero_ne_zero (R := R) fun h0 => hne ?_, ite_one_zero_ne_zero (R := R) fun h0 => hne ?_⟩
    · rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_mul]
    · unfold nameTable
      rw [Finset.prod_eq_zero (Finset.mem_univ x) h0, mul_zero]
  by_cases hvalid : (∀ i ∈ S, ∀ j ∈ S, a i = a j) ∧ ∀ j, j ∉ S → a j = 0
  · rw [ite_eq_left hvalid]
    let v₀ : (j : J) → N → Fin q := fun j y => if y = x ∧ j ∈ holders x then a s₀ else 0
    rw [Finset.sum_eq_single v₀]
    · have hM : ∏ j, (if (if j ∈ S then a j = v₀ j x else a j = 0) ∧ ∀ y, y ≠ x → v₀ j y = 0
          then (1 : R) else 0) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        rw [ite_eq_left]
        refine ⟨?_, fun y hy => by simp [v₀, hy]⟩
        by_cases hj : j ∈ S
        · simp [hj, v₀, hSx hj, hvalid.1 j hj s₀ hs₀]
        · simp [hj, hvalid.2 j hj]
      have hN : nameTable (R := R) holders q v₀ = 1 := by
        refine Finset.prod_eq_one fun y _ => ?_
        rw [ite_eq_left]
        by_cases hy : y = x
        · subst hy
          exact ⟨fun i hi j hj => by simp [v₀, hi, hj], fun j hj => by simp [v₀, hj]⟩
        · exact ⟨fun i _ j _ => by simp [v₀, hy], fun j _ => by simp [v₀, hy]⟩
      rw [hM, hN, one_mul]
    · intro v _ hv
      by_contra hne
      obtain ⟨hM, hagree, hout⟩ := extract v hne
      apply hv
      funext j y
      by_cases hy : y = x
      · subst hy
        by_cases hj : j ∈ holders y
        · have h₀ : a s₀ = v s₀ y := by simpa [hs₀] using (hM s₀).1
          simp [v₀, hj, hagree j hj s₀ (hSx hs₀), h₀]
        · simp [v₀, hj, hout j hj]
      · simp [v₀, hy, (hM j).2 y hy]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hvalid]
    refine (Finset.sum_eq_zero fun v _ => ?_).symm
    by_contra hne
    obtain ⟨hM, hagree, -⟩ := extract v hne
    apply hvalid
    refine ⟨fun i hi j hj => ?_, fun j hj => by simpa [hj] using (hM j).1⟩
    have hi' : a i = v i x := by simpa [hi] using (hM i).1
    have hj' : a j = v j x := by simpa [hj] using (hM j).1
    rw [hi', hj', hagree i (hSx hi) j (hSx hj)]

end NameTables

/-! ## Prices along runs -/

section Prices

variable {R : Type*} [CommSemiring R] {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
  {N : Type} [Fintype N] [DecidableEq N] {q : ℕ} [NeZero q] (F : SpectralPoint R J)

/-- One extrusion raises a spectral value by at most the value of the wire it uses. -/
theorem value_extrude_le (holders : N → Finset J) {x : N} {s r : J} (hs : s ∈ holders x) (hr : r ∉ holders x) :
    F.value (nameTable (R := R) (extrude holders x r) q) ≤
      F.value (nameTable (R := R) holders q) * F.value (sharedLabel (R := R) {s, r} q) :=
  F.value_le_mul_of_restricts_tensor ⟨_, nameTable_extrude_eq_restrict holders hs hr⟩

/-- One send of a run: the name `name` goes from `sender` to `receiver`. -/
structure Send (N J : Type) where
  /-- The name sent. -/
  name : N
  /-- The party that holds it. -/
  sender : J
  /-- The party that receives it. -/
  receiver : J

/-- Who holds which name after a run of sends. -/
def afterRun : (N → Finset J) → List (Send N J) → N → Finset J
  | h, [] => h
  | h, m :: rest => afterRun (extrude h m.name m.receiver) rest

/-- Every send of the run goes from a holder of its name to a party outside the name's scope. -/
def ValidRun : (N → Finset J) → List (Send N J) → Prop
  | _, [] => True
  | h, m :: rest => m.sender ∈ h m.name ∧ m.receiver ∉ h m.name ∧ ValidRun (extrude h m.name m.receiver) rest

/-- The product of the values of the wires a run uses. -/
noncomputable def wireValue (q : ℕ) [NeZero q] (run : List (Send N J)) : NNReal :=
  (run.map fun m => F.value (sharedLabel (R := R) {m.sender, m.receiver} q)).prod

/-- **Along a run, spectral values grow by at most the wires used.** -/
theorem value_nameTable_run_le : ∀ (h : N → Finset J) (run : List (Send N J)), ValidRun h run →
    F.value (nameTable (R := R) (afterRun h run) q) ≤ F.value (nameTable (R := R) h q) * wireValue F q run
  | h, [], _ => by simp [afterRun, wireValue]
  | h, m :: rest, ⟨hs, hr, hv⟩ => by
      calc F.value (nameTable (R := R) (afterRun h (m :: rest)) q)
          ≤ F.value (nameTable (R := R) (extrude h m.name m.receiver) q) * wireValue F q rest :=
            value_nameTable_run_le (extrude h m.name m.receiver) rest hv
        _ ≤ (F.value (nameTable (R := R) h q) * F.value (sharedLabel (R := R) {m.sender, m.receiver} q)) *
              wireValue F q rest := mul_le_mul_left (value_extrude_le F h hs hr) _
        _ = F.value (nameTable (R := R) h q) * wireValue F q (m :: rest) := by
            simp [wireValue, mul_assoc]

/-- Fresh names have value at most `1`: they are local. -/
theorem value_nameTable_fresh_le_one (creator : N → J) :
    F.value (nameTable (R := R) (freshHolders creator) q) ≤ 1 := by
  rw [nameTable_fresh_eq_restrict]
  exact (F.restrict_le _ _).trans_eq F.unit_eq

/-- **Knowing a constant name is free**: a constant label has value at most `1`, so price at most `0`. -/
theorem value_constLabel_le_one (S : Finset J) (c : Fin q) : F.value (constLabel (R := R) S c) ≤ 1 := by
  rw [constLabel_eq_restrict]
  exact (F.restrict_le _ _).trans_eq F.unit_eq

/-- **The price of freshness.** If a run of sends makes a fresh name known to every party of `S`, the wires it uses
are worth at least the label shared by `S`, at every spectral point. In prices: the wires' prices add up to at least
the shared label's price, which on a Euclidean flat is the mean width of `S` times `log q`. -/
theorem value_sharedLabel_le_wireValue (creator : N → J) (run : List (Send N J))
    (hv : ValidRun (freshHolders creator) run) {x : N} {S : Finset J} (hS : S.Nonempty)
    (hSx : S ⊆ afterRun (freshHolders creator) run x) :
    F.value (sharedLabel (R := R) S q) ≤ wireValue F q run :=
  calc F.value (sharedLabel (R := R) S q)
      ≤ F.value (nameTable (R := R) (afterRun (freshHolders creator) run) q) :=
        F.value_le_of_restricts (sharedLabel_restricts_nameTable _ hS hSx)
    _ ≤ F.value (nameTable (R := R) (freshHolders creator) q) * wireValue F q run :=
        value_nameTable_run_le F _ run hv
    _ ≤ 1 * wireValue F q run := mul_le_mul_left (value_nameTable_fresh_le_one F creator) _
    _ = wireValue F q run := one_mul _

end Prices

end Mettapedia.Algebra.AsymptoticSpectrum
