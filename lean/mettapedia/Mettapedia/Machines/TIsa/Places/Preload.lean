module

public import Mettapedia.Machines.TIsa.Places.Bases
public import Mettapedia.Machines.TIsa.FrameWords

/-!
# The lifetime of a cached region base

Only unused registers can be filled from the region descriptors.
The set of occupied registers must account for implicit uses by the
target, for instance the high half of a dividend. A cached base can
replace a frame load at every subsequent occurrence until the
descriptor or the selected register is overwritten.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Places

open SourceSyntax WordExecution FundedLoop


namespace Bases

open FrameWords

variable {P F : Type} {chosen : Finset Region} {loc : ↥chosen ↪ P}
    {a : Edge P F} {s : State} {m : Frame P F}

def Pinned (loc : ↥chosen ↪ P) (s : State) (m : Frame P F) :=
  ∀ i, m.cpu.reg (loc i) = s.frame (pointerSlot i.val)

theorem Pinned.base (h : Pinned loc s m) (ok : Coherent s) (i : ↥chosen) :
    m.cpu.reg (loc i) = (s.regions i.val).base :=
  (h i).trans (ok i.val).1

theorem Pinned.stable {t : State} {n : Frame P F} {ks : Finset (Key P F)}
    (h : Pinned loc s m) (same : t.frame = s.frame)
    (writes : Writes m.cpu n.cpu ks) (free : ∀ i, Key.reg (loc i) ∉ ks) :
    Pinned loc t n := by
  intro i
  rw [same, ← h i]
  exact Eq.symm (writes (.reg (loc i)) (free i))

/-- The selected base really is a physical operand. The LOAD has
no run-time work left at this site. -/
theorem Pinned.read (h : Pinned loc s m) (ready : Fits a s m) (i : ↥chosen) (dst : Reg) :
    Matches (a.define dst (register (loc i))) a
      (execute s (.instruction (.loadFrame .pointer dst (pointerSlot i.val)))) (pass m) := by
  have p := i.val.isLt
  have word : s.frameWord (pointerSlot i.val) = s.frame (pointerSlot i.val) := by
    have low : (pointerSlot i.val).val < 18 := by simp only [pointerSlot]; omega
    have a : pointerSlot i.val ≠ 20 := by omega
    have b : pointerSlot i.val ≠ 21 := by omega
    simp [State.frameWord,a,b]
  have read : (register (loc i)).get m.cpu = some (s.frameWord (pointerSlot i.val)) :=
    congrArg some ((h i).trans word.symm)
  exact .next (ready.deferred read)

variable [DecidableEq P]

/-- Load the selected registers, leaving the rest alone. The values
all come from the frame, so the order of the loads is immaterial. -/
def load (loc : ↥chosen ↪ P) : List ↥chosen → Frame P F → Frame P F
  | [], m => m
  | i :: rest, m =>
    let before := load loc rest m
    {before with cpu := before.cpu.put (loc i) (m.frame (pointerSlot i.val))}

theorem loaded (loc : ↥chosen ↪ P) (items : List ↥chosen) (m : Frame P F) :
    let n := load loc items m
    (∀ i ∈ items, n.cpu.reg (loc i) = m.frame (pointerSlot i.val)) ∧
    (∀ p, (∀ i ∈ items, loc i ≠ p) → n.cpu.reg p = m.cpu.reg p) ∧
    n.cpu.flag = m.cpu.flag ∧ n.cpu.memory = m.cpu.memory ∧
    n.frame = m.frame ∧ n.regions = m.regions ∧ n.spent = m.spent ∧ n.budget = m.budget := by
  induction items with
  | nil => simp [load]
  | cons i rest ih =>
    obtain ⟨hit,miss,kept⟩ := ih
    refine ⟨?_,?_,kept⟩
    · intro j hj
      change Function.update _ (loc i) _ (loc j) = _
      by_cases eq : j = i
      · subst j
        rw [Function.update_self]
      · rw [Function.update_of_ne (loc.injective.ne eq)]
        exact hit j ((List.mem_cons.mp hj).resolve_left eq)
    · intro p absent
      change Function.update _ (loc i) _ p = _
      rw [Function.update_of_ne (absent i List.mem_cons_self).symm]
      exact miss p fun j hj => absent j (List.mem_cons_of_mem _ hj)

theorem install (loc : ↥chosen ↪ P) (items : List ↥chosen) (all : ∀ i, i ∈ items)
    (ready : Fits a s m)
    (spare : ∀ i, ∀ r ∈ a.live, Key.reg (loc i) ∉ (a.layout r).uses m.cpu) :
    Fits a s (load loc items m) ∧ Pinned loc s (load loc items m) := by
  obtain ⟨hit,miss,flags,mem,frame,regions,spent,budget⟩ := loaded loc items m
  refine ⟨⟨?_,regions.trans ready.regions,frame.trans ready.frame,mem.trans ready.memory,
    budget.trans ready.budget,spent.trans ready.spent⟩,fun i =>
      (hit i (all i)).trans (congrFun ready.frame _)⟩
  intro r hr
  have fixed : Fixed m.cpu (load loc items m).cpu ((a.layout r).uses m.cpu) := by
    intro k present
    cases k with
    | flag f => exact (congrFun flags f).symm
    | byte x => exact (congrFun mem x).symm
    | reg p =>
      exact (miss p (fun i _ eq => spare i r hr (eq.symm ▸ present))).symm
  exact ((a.layout r).frame fixed).1.symm.trans (ready.words r hr)

/-- Combine the optimization and the physical installation. -/
theorem Pick.installed {pool reserved : Finset P} {gain : Region → ℕ} {choices : Finset Region}
    (decision : Pick gain (pool \ reserved).card choices chosen) (ready : Fits a s m)
    (covered : ∀ r ∈ a.live, ∀ p, Key.reg p ∈ (a.layout r).uses m.cpu → p ∈ reserved) :
    ∃ (slots : ↥chosen ↪ P) (items : List ↥chosen),
      (∀ i, slots i ∈ pool ∧ slots i ∉ reserved) ∧
      items.length = chosen.card ∧
      Fits a s (load slots items m) ∧ Pinned slots s (load slots items m) ∧
      ∀ alt : Finset Region, alt ⊆ choices → alt.card ≤ (pool \ reserved).card →
        ∑ i ∈ alt, gain i ≤ ∑ i ∈ chosen, gain i := by
  classical
  obtain ⟨slots,good,best⟩ := decision.allocate
  let items := (Finset.univ : Finset ↥chosen).toList
  have ok := install slots items (by simp [items]) ready
    (fun i r hr occurs => (good i).2 (covered r hr _ occurs))
  exact ⟨slots,items,good,by simp [items],ok.1,ok.2,best⟩

end Bases

end Mettapedia.Machines.TIsa.Places
