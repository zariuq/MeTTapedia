module

public import Mettapedia.Machines.TIsa.Places.Total
public import Mettapedia.Machines.TIsa.Funded.NormalForm

/-!
# Reading a placed program in the resource calculus

A physical computation and a graph of resource rewrites need not
take corresponding internal steps. Every reachable prefix of the
graph has one possible terminal multiset. The observable cells of
that multiset are exactly the ones read from the physical outcome.
No registers outside the selected exit's live set are compared.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Places

open SourceSyntax WordExecution FundedLoop


open Cells CellEffects Control StatementEdges WordStatementEdges Regions
open Relation (ReflTransGen)

variable {P F E : Type} {a b r : Edge P F}

def Visible (a : Edge P F) (c : WordCell) : Prop :=
  ∀ i, c = .data (.register i) → i ∈ a.live

theorem Fits.cell {s m} (ready : Fits a s m) {c : WordCell}
    (vis : Visible a c) : cells s c = cells (a.read m) c := by
  have same := ready.read
  cases c with
  | frame => exact congrFun same.frame _
  | budget => exact same.budget
  | spent => exact same.spent
  | data key =>
    cases key with
    | register i => exact same.registers i (vis i rfl)
    | byte => simp only [cells, WordRecipes.cells, same.memory]
    | capabilityBase | capabilityLength | capabilityMode =>
      simp only [cells, WordRecipes.cells, same.regions]

def Shows (a : Edge P F) (m : Frame P F) (z : Resources) : Prop :=
  ∀ c ∈ cellWindow, Visible a c → ∀ w,
    Cell.mk (.inr (.cell c)) w ∈ z ↔ cells (a.read m) c = w

theorem Fits.shows {s m} (ready : Fits a s m) (k : ℕ) (pc : Word)
    (bank : Bank) (status payload : Word) :
    Shows a m (encode (window k) (config pc (cells s) bank status payload)) := by
  intro c hc visible w
  rw [mem_encode, and_iff_right (cell_mem k hc)]
  exact iff_of_eq (congrArg (· = w) (ready.cell visible))

def Reports (b r : Edge P F) (z : Resources) :
    Option (Structured.Flow (Frame P F)) → Prop
  | none => False
  | some (.continuing m) => Cell.mk (.inl 0) 1 ∈ z ∧ Shows b m z
  | some (.returned tag value m) =>
    Cell.mk (.inl 0) 0 ∈ z ∧ Cell.mk (.inr .outcome) tag.word ∈ z ∧
    Cell.mk (.inr .payload) value ∈ z ∧ Shows r m z

theorem Matches.reports {f g z} (h : Matches b r f g) (k : ℕ) (des : Describes f z) :
    Reports b r (encode (window k) z) g := by
  cases h with
  | next ready =>
    obtain ⟨bank, tag, value, rfl⟩ := des
    exact ⟨(mem_encode ..).mpr ⟨Finset.mem_insert_self ..,rfl⟩, ready.shows k _ bank _ _⟩
  | ret ready =>
    obtain ⟨bank, rfl⟩ := des
    refine ⟨(mem_encode ..).mpr ⟨Finset.mem_insert_self ..,rfl⟩,
      (mem_encode ..).mpr ⟨?_,rfl⟩, (mem_encode ..).mpr ⟨?_,rfl⟩, ready.shows k _ bank _ _⟩ <;>
      simp [window]

/-- From any finite prefix, all schedules end in the same resources.
The equality for each readable byte or register is an equivalence
about membership in those resources, including the missing-byte tag. -/
theorem Emits.terminal {family : Lowering.Family E 0} {x : Extended.Form E}
    {t : RegionCode P F} {s m} {bank : Bank} {status payload : Word} {y : Resources}
    (emit : Emits family.operation r x a b b t) (ready : Fits a s m)
    (room : 2 + (Lowering.lower family x).width ≤ 2 ^ 64)
    (path : ReflTransGen (Rewrite (Lowering.lower family x).graph)
      (encode (window (2 + (Lowering.lower family x).width))
        (config 2 (cells s) bank status payload)) y) :
    let g := (Lowering.lower family x).graph
    Acc (fun next here => Rewrite g here next) y ∧
      ∃ last, Reports b r last (t pass m) ∧
        ∀ z, (ReflTransGen (Rewrite g) y z ∧ Final g z) ↔ z = last := by
  intro g
  obtain ⟨image,law⟩ := Lowering.lower_exact family x room s bank status payload
  refine ⟨law.terminates y path, encode (window (2 + (Lowering.lower family x).width)) image,
    (emit.program ready).reports (2 + (Lowering.lower family x).width) law.describes, ?_⟩
  intro z
  constructor
  · rintro ⟨tail,last⟩
    exact (law.precisely z).mp ⟨path.trans tail,last⟩
  · rintro rfl
    exact ⟨law.continues y path, ((law.precisely _).mpr rfl).2⟩

end Mettapedia.Machines.TIsa.Places
