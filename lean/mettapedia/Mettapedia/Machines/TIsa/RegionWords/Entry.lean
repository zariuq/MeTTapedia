module

public import Mettapedia.Machines.TIsa.RegionWords.Requirements
public import Mettapedia.Machines.TIsa.Places.Total

/-!
# Admitted source stores have physical entries

Register zero belongs to the caller's frame. The remaining eleven
are enough exactly when the live locations and the temporary demand
fit together, and every assignment has an actual location. This
criterion is derived from source expressions and substitution.

For every admissible store the compiler's input state, frame words
and physical registers can be supplied. The chosen execution exists,
and every observed result is characterized in both directions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.RegionWords

open SourceSyntax WordExecution FundedLoop


namespace Pressure

variable {m n : ℕ} {ρ : Places n} {free : List Reg}

def vacant (ρ : Places n) : Finset Reg :=
  Finset.univ \ insert 0 (Finset.univ.image ρ)

theorem slots (distinct : Function.Injective ρ) (locals : ∀ i, ρ i ≠ 0) :
    (vacant ρ).card = 12 - (n+1) := by
  have reserved : 0 ∉ Finset.univ.image ρ := by
    intro mem
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp mem
    exact locals i e
  rw [vacant, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_insert_of_notMem reserved, Finset.card_image_of_injective _ distinct]
  simp [Reg]

theorem capacity (h : Layout ρ free) : n + free.length ≤ 11 := by
  have reserved : 0 ∉ Finset.univ.image ρ := by
    intro mem
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp mem
    exact h.locals i e
  have base : (insert (0 : Reg) (Finset.univ.image ρ)).card ≤ 12 :=
    Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem reserved, Finset.card_image_of_injective _ h.distinct,
    Finset.card_univ, Fintype.card_fin] at base
  have rest : free.toFinset ⊆ vacant ρ := by
    intro d hd
    have mem := List.mem_toFinset.mp hd
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro taken
    rcases Finset.mem_insert.mp taken with eq | used
    · exact h.reserved (eq ▸ mem)
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp used
      exact h.apart i mem
  have count := Finset.card_le_card rest
  rw [slots h.distinct h.locals, List.toFinset_card_of_nodup h.fresh] at count
  omega

theorem allocate {k : ℕ} (limit : n + k ≤ 11) :
    ∃ (ρ : Places n) (free : List Reg), Layout ρ free ∧ k ≤ free.length := by
  let names : Places n := fun i => ⟨i.val+1,by omega⟩
  have inj : Function.Injective names := by
    intro i j eq
    exact Fin.ext (Nat.succ.inj (congrArg Fin.val eq))
  have pos : ∀ i, names i ≠ 0 := by
    intro i equal
    have val := congrArg Fin.val equal
    change i.val + 1 = 0 at val
    omega
  refine ⟨names,(vacant names).toList,⟨inj,?_,pos,Finset.nodup_toList _,?_⟩,?_⟩
  · intro i present
    have no := (Finset.mem_sdiff.mp (Finset.mem_toList.mp present)).2
    exact no (Finset.mem_insert_of_mem (Finset.mem_image_of_mem names (Finset.mem_univ i)))
  · intro present
    have no := (Finset.mem_sdiff.mp (Finset.mem_toList.mp present)).2
    exact no (Finset.mem_insert_self ..)
  · rw [Finset.length_toList,slots inj pos]
    omega

def Legal (x : Store n) :=
  x.heap.Within ∧ ∀ cap, (x.heap.regions cap).base.toNat +
    (x.heap.regions cap).length.toNat < 2 ^ 64

theorem entry_iff (layout : Layout ρ free) (x : Store n) :
    (∃ state, Realizes ρ x state) ↔ Legal x := by
  constructor
  · rintro ⟨state,h⟩
    exact ⟨h.within,h.fits⟩
  · rintro ⟨valid,room⟩
    let s : State := ⟨Function.extend ρ x.locals (fun _ => 0), x.heap.regions,
      FrameWords.record x.heap.regions (fun _ => 0),x.heap.memory,x.heap.budget,x.heap.spent⟩
    exact ⟨s,fun i => layout.distinct.extend_apply x.locals (fun _ => 0) i,
      rfl,rfl,rfl,rfl,FrameWords.record_coherent s (fun _ => 0) rfl,valid,room⟩

/-- All premises on the left are statements about the scoped source.
On the right the physical register names may be chosen by the target.
Every legal input has a terminating observation, including early exits. -/
theorem admits_iff {P F : Type} [DecidableEq P] (p : Reg ↪ P) (flags : F → Bool)
    (cmd : Cmd m false) (σ : Subst m n) :
    assignable σ cmd = true ∧ n + need σ cmd ≤ 11 ↔
      ∃ (names : Places n) (regs : List Reg) (code : Code),
        Layout names regs ∧ cmd.compile σ names regs = some code ∧
        ∀ x : Store n, Legal x →
          ∃ (s : State) (target : TIsa.Places.Frame P F),
            Realizes names x s ∧ TIsa.Places.Fits (TIsa.Places.Homes.bank p) s target ∧
            target.cpu.flag = flags ∧
            (∃ y sig, Run σ.meaning cmd x y sig) ∧
            (∀ y sig, Run σ.meaning cmd x y sig ↔
              (TIsa.Places.Homes.program p code TIsa.Places.pass target).map
                (TIsa.Places.readExit (TIsa.Places.Homes.bank p) (TIsa.Places.Homes.bank p)
                  (snapshot names) (snapshot names)) = some (TIsa.Places.finish y sig)) := by
  constructor
  · rintro ⟨writes,room⟩
    obtain ⟨names,regs,layout,spare⟩ := allocate room
    have ready := (command cmd σ names regs).mpr ⟨writes,spare⟩
    obtain ⟨code,compiled⟩ := Option.isSome_iff_exists.mp ready
    refine ⟨names,regs,code,layout,compiled,?_⟩
    intro x legal
    obtain ⟨s,h⟩ := (entry_iff layout x).mpr legal
    let cpu : TIsa.Places.Machine P F :=
      ⟨Function.extend p s.registers (fun _ => 0),flags,s.memory⟩
    let t : TIsa.Places.Frame P F := ⟨cpu,s.regions,s.frame,s.budget,s.spent⟩
    have atEntry : TIsa.Places.Fits (TIsa.Places.Homes.bank p) s t := by
      refine ⟨?_,rfl,rfl,rfl,rfl,rfl⟩
      intro i _
      exact congrArg some (p.injective.extend_apply s.registers (fun _ => 0) i)
    exact ⟨s,t,h,atEntry,rfl,cmd.runs compiled x legal.1,fun _ _ =>
      TIsa.Places.homes_iff p layout h compiled atEntry⟩
  · rintro ⟨names,regs,code,layout,compiled,_⟩
    obtain ⟨writes,room⟩ := (command cmd σ names regs).mp
      (Option.isSome_iff_exists.mpr ⟨_,compiled⟩)
    exact ⟨writes,(Nat.add_le_add_left room _).trans (capacity layout)⟩

end Pressure

end Mettapedia.Machines.TIsa.RegionWords

