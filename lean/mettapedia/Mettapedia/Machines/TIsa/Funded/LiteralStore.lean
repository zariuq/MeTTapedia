module

public import Mettapedia.Machines.TIsa.Funded.Assembly
public import Mettapedia.Machines.TIsa.Places.Store

/-!
# A literal at the value port of a store

The pointer is still read from the old state. The value comes directly
from the instruction. A store reads four words (base, length, mode and
pointer), regardless of the stored value. It replaces only the selected
bytes. One refusal edge covers both read-only and out-of-range accesses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Regions

open SourceSyntax WordExecution Cells CellEffects Control StatementEdges WordStatementEdges

structure LiteralStore where
  width : Width
  region : Region
  pointer : Reg
  displacement : BitVec 32
  value : Word
  deriving DecidableEq, Repr

namespace LiteralStore

variable (op : LiteralStore)

def address (s : State) :=
  Places.destination (s.regions op.region) (s.registers op.pointer) op.displacement op.width

def bytes := unpackBytes op.width.bytes op.value

def block : Block where
  run s := match op.address s with
    | some a => .continuing (s.storeBytes a op.bytes)
    | none => fail .invalidInput s
  paid s h := by split <;> exact ⟨rfl,le_rfl,h⟩

/-- This is the same store as the one justified by the placement law.
No scratch register or non-aliasing assumption is required. -/
theorem placement (s : State) :
    op.block.run s = match Places.store s op.width op.region op.pointer op.displacement
        (.immediate op.value) with
      | .ok t => .continuing t
      | .error e => fail e s := by
  simp only [block,address,Places.store,bytes,BinaryOperand.value]
  cases Places.destination (s.regions op.region) (s.registers op.pointer) op.displacement op.width <;> rfl

/-- Substitute a word at the final input to the register store's guard.
Only the pointer register remains among the inputs. -/
def recipe (a : ℕ) : Recipe WordRecipes.Key where
  inputs := Memory.capabilityKeys op.region.val ++ [.register op.pointer]
  outputs := Memory.byteKeys a op.width.bytes
  guard ins outs :=
    (MemoryInstructions.storeRecipe op.width op.region.val op.pointer op.pointer
      op.displacement.toInt a).guard (ins ++ [op.value]) outs

theorem guard_iff (a : ℕ) (u v : WordRecipes.Key → Word) :
    (op.recipe a).guard ((op.recipe a).inputs.map u) ((op.recipe a).outputs.map v) = true ↔
      u (.capabilityMode op.region.val) = 2 ∧
      Memory.access? (u (.capabilityBase op.region.val)) (u (.capabilityLength op.region.val))
        (u (.register op.pointer)) op.displacement.toInt op.width.bytes = some a ∧
      (Memory.byteKeys a op.width.bytes).map v = Memory.byteWords op.bytes := by
  simp [recipe,MemoryInstructions.storeRecipe,MemoryInstructions.storeSpec,Memory.Store.recipe,
    Memory.capabilityKeys,MemoryInstructions.memoryWidth_bytes,and_assoc,bytes]

theorem specialize (a : ℕ) (u v : WordRecipes.Key → Word) (r : Reg)
    (bound : u (.register r) = op.value) :
    let original := MemoryInstructions.storeRecipe op.width op.region.val op.pointer r
      op.displacement.toInt a
    (op.recipe a).guard ((op.recipe a).inputs.map u) ((op.recipe a).outputs.map v) = true ↔
      original.guard (original.inputs.map u) (original.outputs.map v) = true := by
  dsimp only
  rw [guard_iff, MemoryInstructions.store_guard_iff, bound]
  rfl

theorem functional (a : ℕ) : Functional (op.recipe a) := by
  intro u v w first second
  exact ((op.guard_iff a u v).mp first).2.2.trans ((op.guard_iff a u w).mp second).2.2.symm

def bad : Recipe (Slot WordCell) :=
  failing (accessReads op.region op.pointer) (boundsFails true op.width op.displacement) .invalidInput

def rules (halt pc next : Word) : Graph :=
  fun e => (∃ a : ℕ, a + op.width.bytes ≤ 2^64 ∧ e = edge pc next (lift (op.recipe a))) ∨
    e = edge pc halt op.bad

theorem placed (halt : Word) (n : ℕ) (next : Word) :
    Placed (op.rules halt (pointAt n) next) n (n+1) := by
  apply single
  · rintro e (⟨a,_,rfl⟩ | rfl) <;> exact ⟨rfl,rfl⟩
  · intro c e f he hf
    have excludes (a : ℕ) :
        Agree c (edge (pointAt n) next (lift (op.recipe a))) (edge (pointAt n) halt op.bad) := by
      apply agree_of_exclusive
      intro _ _ store stop
      have success := (op.guard_iff a _ _).mp (lifted_fires store).2
      have refused := (halting_fires stop).2
      rw [accessReads_words] at refused
      simp [boundsFails,success.1,success.2.1] at refused
    rcases he with ⟨a,_,rfl⟩ | rfl <;> rcases hf with ⟨b,_,rfl⟩ | rfl
    · by_cases eq : a = b
      · subst b
        exact agree_self (lift_functional (op.functional a)) c
      · apply agree_of_exclusive
        intro _ _ x y
        have first := (op.guard_iff a _ _).mp (lifted_fires x).2
        have second := (op.guard_iff b _ _).mp (lifted_fires y).2
        exact eq (Option.some.inj (first.2.1.symm.trans second.2.1))
    · exact excludes a
    · exact (excludes b).symm
    · exact agree_self (halting_functional _ _ _ _) c
  · intro l
    have read : ∀ i ∈ accessReads op.region op.pointer, (Sum.inr i : Address) ∈ window l := by
      intro i member
      obtain ⟨key,h,rfl⟩ := List.mem_map.mp member
      rcases List.mem_append.mp h with cap|reg
      · exact capability_mem l op.region key cap
      · rw [List.mem_singleton.mp reg]
        exact register_mem l op.pointer
    rintro e (⟨a,h,rfl⟩|rfl)
    · apply edge_inside _ _ _ _ read
      intro out ho
      simp only [lift,recipe,Memory.byteKeys,List.map_map,List.mem_map] at ho
      obtain ⟨j,hj,rfl⟩ := ho
      exact byte_mem l (by have := List.mem_range.mp hj; omega)
    · exact edge_inside _ _ _ _ read (halting_outputs _ _ _ _ _)

theorem written (s : State) (a : ℕ) :
    (Memory.byteKeys a op.width.bytes).map (WordRecipes.cells (s.storeBytes a op.bytes)) =
      Memory.byteWords op.bytes := by
  have length : op.bytes.length = op.width.bytes := unpackBytes_length _ _
  apply List.ext_getElem
  · simp [Memory.byteKeys,Memory.byteWords,length]
  · intro j h _
    have hj : j < op.width.bytes := by simpa [Memory.byteKeys] using h
    simp only [Memory.byteKeys,List.getElem_map,List.getElem_range,Memory.byteWords,
      WordRecipes.cells,State.storeBytes]
    rw [WordRecipes.writeBytes_at _ _ _ j (by omega),List.getElem?_eq_getElem (by omega)]
    rfl

theorem kept (s : State) (a : ℕ) :
    ∀ key, key ∉ (op.recipe a).writes →
      WordRecipes.cells (s.storeBytes a op.bytes) key = WordRecipes.cells s key := by
  intro key other
  rw [WordRecipes.cells_storeBytes,show op.bytes.length = op.width.bytes from unpackBytes_length _ _]
  exact overwrite_outside _ _ _ key other

theorem executes {ctx : Context} {pc next : Word}
    (mem : ctx.Has (op.rules ctx.halt pc next)) :
    ctx.Closed pc next op.block := by
  intro s r tag payload
  simp only [block]
  cases loc : op.address s with
  | none =>
    refine ⟨r,fun _ _ => rfl,halts (layout := layout ctx.halt) ctx.inside
      (mem _ (.inr rfl)) (cells s) r tag payload ?_⟩
    have read : (accessReads op.region op.pointer).map (slots (cells s) r tag payload) =
        [(s.regions op.region).base,(s.regions op.region).length,
          WordRecipes.modeWord (s.regions op.region).mode,s.registers op.pointer] := by
      simp [accessReads,Memory.capabilityKeys,slots,cells,WordRecipes.cells,op.region.isLt]
    rw [read]
    by_cases mode : (s.regions op.region).mode = .readWrite
    · simp [address,Places.destination,mode] at loc
      have outside : Memory.access? (s.regions op.region).base (s.regions op.region).length
          (s.registers op.pointer) op.displacement.toInt op.width.bytes = none := loc
      simp [boundsFails,outside]
    · have h := mt (WordRecipes.writable_iff _).mp mode
      simp only [boundsFails, ↓reduceIte, Bool.or_eq_true, bne_iff_ne]
      exact Or.inl h
  | some a =>
    simp only [address,Places.destination] at loc
    split at loc <;> try contradiction
    rename_i writable
    have fits := Memory.access?_no_wrap _ _ _ _ _ _ loc
    refine ⟨r,tag,payload,fun _ _ => rfl,?_⟩
    apply moves ctx.inside (mem _ (.inl ⟨a,fits,rfl⟩))
    · simp only [encoding]
      rw [lift_guard, guard_iff, WordRecipes.mode_cells, WordRecipes.writable_iff,
        WordRecipes.access_cells]
      exact ⟨writable,loc,op.written s a⟩
    · exact lift_outside _ s _ r tag payload (op.kept s a) rfl rfl rfl

def lower (halt : Word) : Lowering halt (.atom op.block) where
  width := 1
  build n next _ := op.rules halt (pointAt n) next
  placed n next _ := op.placed halt n next
  opens ctx _ _ _ same _ member := by
    subst halt
    exact Context.Closed.atom (op.executes member)

end LiteralStore
end Mettapedia.Machines.TIsa.FundedLoop.Regions
