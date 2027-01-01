module

public import Mettapedia.Machines.TIsa.Places.Live

/-!
# Saving just the words threatened by an overwrite

The selector has a live set and a bound on the resources about to change.
For each threatened word it can use a separate free target register.
The forward pass reads the current machine, one copy at a time. There is
no implicit snapshot of all registers. If free registers are scarce the
caller must choose another layout or insert spills.

The bound counts word materializations. A target can need several
instructions to materialize a word, or reuse one save for equal words.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Places

open SourceSyntax WordExecution

variable {P F : Type*} [DecidableEq P] [DecidableEq F]

def Machine.put (m : Machine P F) (p : P) (x : Word) : Machine P F :=
  {m with reg := Function.update m.reg p x}

omit [DecidableEq F] in
theorem put_writes (m : Machine P F) (p : P) (x : Word) :
    Writes m (m.put p x) {.reg p} := by
  intro k outside
  cases k with
  | reg q =>
    have diff : q ≠ p := by simpa using outside
    simp [Same, Machine.put, diff]
  | byte | flag => rfl

/-- This predicate depends on the live values, their current placement
and the actual addresses that placement will read. -/
def risk (L : Layout P F) (m : Machine P F) (live : Finset Reg)
    (ks : Finset (Key P F)) : Finset Reg :=
  live.filter (fun r => ¬ Disjoint ((L r).uses m) ks)

@[simp] theorem mem_risk {L : Layout P F} {m : Machine P F} {live : Finset Reg}
    {ks : Finset (Key P F)} {r : Reg} :
    r ∈ risk L m live ks ↔ r ∈ live ∧ ¬ Disjoint ((L r).uses m) ks :=
  Finset.mem_filter

theorem none_at_risk (L : Layout P F) (m : Machine P F) (live : Finset Reg)
    (ks : Finset (Key P F)) :
    risk L m live ks = ∅ ↔ Protected L m live ks := by
  simp [Finset.eq_empty_iff_forall_notMem, Protected]

/-- A scheduled copy reads a word at the time of the move. An unavailable
word prevents scheduling the entire block. -/
def save (toReg : Reg → P) :
    List Reg → Layout P F → Machine P F → Option (Layout P F × Machine P F)
  | [], L, m => some (L,m)
  | r :: rs, L, m =>
    match (L r).get m with
    | none => none
    | some x => save toReg rs (Function.update L r (register (toReg r))) (m.put (toReg r) x)

variable {s : State} {L : Layout P F} {m : Machine P F} {live : Finset Reg}
    {ks : Finset (Key P F)} {toReg : Reg → P}

private theorem copies (rs : List Reg) (h : Holds L s m live)
    (members : ∀ r ∈ rs, r ∈ live)
    (distinct : rs.Pairwise (fun i j => toReg i ≠ toReg j))
    (fresh : ∀ r ∈ rs, ∀ v ∈ live, Key.reg (toReg r) ∉ (L v).uses m)
    (untouched : ∀ r ∈ rs, Key.reg (toReg r) ∉ ks)
    (covered : ∀ v ∈ live, v ∉ rs → Disjoint ((L v).uses m) ks) :
    ∃ B n, save toReg rs L m = some (B,n) ∧ n.memory = m.memory ∧
      Holds B s n live ∧ Protected B n live ks ∧
      Writes m n ((rs.map (Key.reg ∘ toReg)).toFinset) := by
  induction rs generalizing L m with
  | nil =>
    exact ⟨L,m,rfl,rfl,h,fun v hv => covered v hv (by simp),no_write m⟩
  | cons r rs ih =>
    obtain ⟨different,tail⟩ := List.pairwise_cons.mp distinct
    have have_r := members r List.mem_cons_self
    have emitted := h r have_r
    let n := m.put (toReg r) (s.registers r)
    let B : Layout P F := Function.update L r (register (toReg r))
    have moved : Writes m n {.reg (toReg r)} := put_writes _ _ _
    have kept : Protected L m live {.reg (toReg r)} := by
      intro v hv
      exact Finset.disjoint_singleton_right.mpr (fresh r List.mem_cons_self v hv)
    have unchanged (v : Reg) (hv : v ∈ live) (vr : v ≠ r) :
        (B v).uses n = (L v).uses m := by
      simp only [B, Function.update_of_ne vr]
      exact ((L v).frame (moved.fixed (kept v hv))).2.symm
    have moved_r : (B r).uses n = {.reg (toReg r)} := by simp [B,register,View.map,View.reg]
    have ready : Holds B s n live := by
      intro v hv
      by_cases e : v = r
      · subst v
        simp [B,n,register,View.map,View.reg,Machine.put]
      · simp only [B, Function.update_of_ne e]
        exact h.after moved kept v hv
    have available : ∀ i ∈ rs, ∀ v ∈ live, Key.reg (toReg i) ∉ (B v).uses n := by
      intro i hi v hv
      by_cases vr : v = r
      · subst v
        rw [moved_r]
        simp [(different i hi).symm]
      · rw [unchanged v hv vr]
        exact fresh i (List.mem_cons_of_mem _ hi) v hv
    have now : ∀ v ∈ live, v ∉ rs → Disjoint ((B v).uses n) ks := by
      intro v hv rest
      by_cases vr : v = r
      · subst v
        rw [moved_r]
        exact Finset.disjoint_singleton_left.mpr (untouched r List.mem_cons_self)
      · rw [unchanged v hv vr]
        exact covered v hv (by simp [vr,rest])
    obtain ⟨C,p,run,mem,sound,safe,wrote⟩ :=
      ih ready (fun i hi => members i (List.mem_cons_of_mem _ hi)) tail available
        (fun i hi => untouched i (List.mem_cons_of_mem _ hi)) now
    refine ⟨C,p,?_,mem,sound,safe,?_⟩
    · simpa only [save,emitted] using run
    · simpa using moved.trans wrote

/-- Traverse the twelve logical registers in register order. There is
no ordering requirement on the underlying set representation. -/
def order (rs : Finset Reg) : List Reg :=
  (List.finRange 12).filter (fun r => decide (r ∈ rs))

@[simp] theorem mem_order {rs : Finset Reg} {r : Reg} : r ∈ order rs ↔ r ∈ rs := by
  simp [order]

theorem order_unique (rs : Finset Reg) : (order rs).Nodup :=
  (List.nodup_finRange _).filter _

theorem order_length (rs : Finset Reg) : (order rs).length = rs.card := by
  have same : (order rs).toFinset = rs := by ext; simp
  have count := congrArg Finset.card same
  rw [List.card_toFinset, (order_unique rs).dedup] at count
  exact count

/-- Allocate enough fresh destinations for the endangered set alone.
Once this executes, any physical transition within the advertised
write footprint is safe for the surviving logical registers. -/
theorem save_risk (h : Holds L s m live)
    (distinct : Set.InjOn toReg (risk L m live ks : Set Reg))
    (fresh : ∀ r ∈ risk L m live ks, ∀ v ∈ live, Key.reg (toReg r) ∉ (L v).uses m)
    (untouched : ∀ r ∈ risk L m live ks, Key.reg (toReg r) ∉ ks) :
    ∃ B n, save toReg (order (risk L m live ks)) L m = some (B,n) ∧
      n.memory = m.memory ∧ Holds B s n live ∧ Protected B n live ks ∧
      Writes m n ((risk L m live ks).image (Key.reg ∘ toReg)) ∧
      ∀ p, Writes n p ks → Holds B s p live := by
  let rs := (order (risk L m live ks))
  have pair : rs.Pairwise (fun i j => toReg i ≠ toReg j) := by
    refine List.Pairwise.imp_of_mem ?_ (order_unique _)
    intro i j hi hj ne eq
    exact ne (distinct (mem_order.mp hi) (mem_order.mp hj) eq)
  have covers (v : Reg) (hv : v ∈ live) (rest : v ∉ rs) : Disjoint ((L v).uses m) ks := by
    by_contra clash
    exact rest (mem_order.mpr (mem_risk.mpr ⟨hv,clash⟩))
  obtain ⟨B,n,run,mem,ready,kept,wrote⟩ := copies rs h
    (fun r hr => (mem_risk.mp (mem_order.mp hr)).1) pair
    (fun r hr => fresh r (mem_order.mp hr))
    (fun r hr => untouched r (mem_order.mp hr)) covers
  refine ⟨B,n,run,mem,ready,kept,?_,fun _ w => ready.after w kept⟩
  have same : (rs.map (Key.reg ∘ toReg : Reg → Key P F)).toFinset =
      (risk L m live ks).image (Key.reg ∘ toReg) := by
    ext k
    simp [rs]
  rwa [← same]

theorem copy_count (L : Layout P F) (m : Machine P F) (live : Finset Reg)
    (ks : Finset (Key P F)) :
    (order (risk L m live ks)).length ≤ live.card := by
  rw [order_length]
  exact Finset.card_le_card (Finset.filter_subset _ _)

end Mettapedia.Machines.TIsa.Places
