module

public import Mettapedia.Machines.TIsa.AddressWindow
public import Mettapedia.Machines.TIsa.FrameWords

/-!
# Pointers at known offsets from their region's base

An **offset fact** about a register records that it holds the base of a region plus a known number
of bytes. Offset facts are the value facts of pointers formed by ADDR from a region's base:

* the frame load of a region's descriptor word as a pointer gives that region's base, offset 0, when
  the descriptors are coherent (`frameFact`);
* an ADDR without index, from a register with a fact in the ADDR's region, moves the offset by its
  displacement: when the ADDR succeeds its result is the pointer plus the displacement
  (`addressFact`);
* a move that copies its word copies the source's fact, and any other write of the register forgets
  it (`transfer`);
* at a merge equal facts survive (`join`), and a bounded loop forgets the fact of every register it
  may write (`forgetWrites`).

Facts true before a statement give the facts through it at every state the statement continues with
(`Holds.through`); the descriptors stay coherent along a run, so the frame loads inside the statement
are covered. An indexed ADDR forgets its result's fact: its offset depends on the index's value.

With a program's declarations and a valid entry, an access through a register with an offset fact is
statically inside its region when the offset plus the displacement is (`AccessRealizations`).

The controls compute the fact of a pointer formed by ADDR from a frame-loaded base, and show that an
indexed ADDR, a narrowing move and a merge of different offsets forget it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.PointerOffsets

open SourceSyntax WordExecution AddressWindow

/-- **An offset fact about a register**: its value is the base of `region` plus `offset`. -/
structure OffsetFact where
  region : Region
  offset : Nat
  deriving DecidableEq, Repr

/-- Offset facts for some registers. -/
abbrev OffsetFacts := Reg → Option OffsetFact

namespace OffsetFacts

/-- No facts. -/
def empty : OffsetFacts := fun _ => none

/-- The facts are true of a state. -/
def Holds (facts : OffsetFacts) (state : State) : Prop :=
  ∀ reg fact, facts reg = some fact →
    (state.registers reg).toNat = (state.regions fact.region).base.toNat + fact.offset

theorem empty_holds (state : State) : empty.Holds state :=
  fun _ _ recorded => by cases recorded

/-- A write of `dst` keeps the facts of every other register, and the fact recorded for `dst` is true
of the new state. -/
theorem Holds.update {facts : OffsetFacts} {state following : State} (holds : facts.Holds state)
    {dst : Reg} {fact : Option OffsetFact} (regions : following.regions = state.regions)
    (others : ∀ reg, reg ≠ dst → following.registers reg = state.registers reg)
    (sound : ∀ recorded, fact = some recorded →
      (following.registers dst).toNat = (following.regions recorded.region).base.toNat + recorded.offset) :
    OffsetFacts.Holds (Function.update facts dst fact) following := by
  intro reg recorded entry
  by_cases same : reg = dst
  · subst same
    rw [Function.update_self] at entry
    exact sound recorded entry
  · rw [Function.update_of_ne same] at entry
    rw [regions, others reg same]
    exact holds reg recorded entry

/-! ## Transfer through an instruction -/

/-- The fact ADDR establishes: without an index, from a register with a fact in the ADDR's region,
the offset moved by the displacement; otherwise none. -/
def addressFact (facts : OffsetFacts) (region : Region) (source : Reg) (index : Option Reg)
    (displacement : Int) : Option OffsetFact :=
  match index, facts source with
  | none, some fact =>
    if fact.region = region then some ⟨region, ((fact.offset : Int) + displacement).toNat⟩ else none
  | _, _ => none

/-- The fact a frame load establishes: loading a region's descriptor base word as a pointer gives
the region's base. -/
def frameFact (ty : TypeTag) (slot : Fin 24) : Option OffsetFact :=
  if described : ty = .pointer ∧ slot.val < 18 ∧ slot.val % 2 = 0 then
    some ⟨⟨slot.val / 2, by have := described.2.1; omega⟩, 0⟩
  else none

/-- The facts after an instruction. ADDR establishes `addressFact` for its result, a pointer frame
load of a descriptor establishes `frameFact`, a move that copies its word copies the source's fact,
and any other write forgets the written register's fact. -/
def transfer (facts : OffsetFacts) (code : Instr) : OffsetFacts :=
  match code with
  | .address region dst source index _ displacement =>
      Function.update facts dst (facts.addressFact region source index displacement.toInt)
  | .move ty dst source => Function.update facts dst (if copiesWord ty then facts source else none)
  | .loadFrame ty dst slot => Function.update facts dst (frameFact ty slot)
  | other =>
    match other.destination? with
    | some dst => Function.update facts dst none
    | none => facts

/-- A pointer frame load of a descriptor's base word reads the region's base, at coherent
descriptors. -/
theorem frameFact_sound {state : State} (coherent : FrameWords.Coherent state) {ty : TypeTag} {slot : Fin 24}
    {fact : OffsetFact} (recorded : frameFact ty slot = some fact) {value : Word}
    (checked : MemoryInstructions.checkedWord ty (state.frameWord slot) = some value) :
    value.toNat = (state.regions fact.region).base.toNat + fact.offset := by
  unfold frameFact at recorded
  split at recorded
  · rename_i described
    cases recorded
    obtain ⟨pointer, below, even⟩ := described
    subst pointer
    have slotEq : FrameWords.pointerSlot ⟨slot.val / 2, by omega⟩ = slot := by
      apply Fin.ext
      simp only [FrameWords.pointerSlot]
      omega
    have word := (FrameWords.descriptor_words state coherent ⟨slot.val / 2, by omega⟩).1
    rw [slotEq] at word
    simp only [MemoryInstructions.checkedWord, ScalarInstructions.boolInputs, ScalarInstructions.normalize,
      word] at checked
    simp at checked
    subst checked
    rfl
  · cases recorded

/-- **Soundness of the transfer**: facts true before a successful instruction, at coherent
descriptors, give the facts after it. -/
theorem Holds.transfer {facts : OffsetFacts} {state following : State} {code : Instr}
    (holds : facts.Holds state) (coherent : FrameWords.Coherent state)
    (ran : instruction state code = .ok following) : (facts.transfer code).Holds following := by
  obtain ⟨regions, others⟩ := instruction_frame ran
  cases code
  case address region dst source index scale displacement =>
    obtain ⟨formed, formedEq, rfl⟩ := address_step_result ran
    have bounded := MemoryInstructions.address?_no_wrap _ _ _ _ _ _ formedEq
    refine holds.update rfl (fun reg apart => Function.update_of_ne apart _ _) ?_
    intro recorded entry
    show (Function.update state.registers dst (BitVec.ofNat 64 formed) dst).toNat = _
    rw [Function.update_self, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded]
    unfold addressFact at entry
    cases index with
    | some _ => cases entry
    | none =>
      cases sourced : facts source with
      | none => simp only [sourced] at entry; cases entry
      | some sourceFact =>
        simp only [sourced] at entry
        split at entry
        · rename_i sameRegion
          cases entry
          have sourceAt := holds source sourceFact sourced
          rw [sameRegion] at sourceAt
          obtain ⟨equal, inside, _⟩ := unindexed_address _ _ _ _ _ formedEq
          simp only [granted] at inside
          rw [regions]
          dsimp only
          omega
        · cases entry
  case move ty dst source =>
    have value : following.registers dst = ScalarInstructions.normalize ty (state.registers source) := by
      rw [move_instruction] at ran
      split at ran
      · cases ran
        exact Function.update_self _ _ _
      · cases ran
    refine holds.update regions (fun reg apart => others reg (fun same => apart (Option.some.inj same).symm)) ?_
    intro recorded entry
    split at entry
    · next copies =>
      rw [regions, value, normalize_of_copiesWord copies]
      exact holds source recorded entry
    · cases entry
  case loadFrame ty dst slot =>
    simp only [instruction] at ran
    split at ran
    · next value checked =>
      cases ran
      refine holds.update rfl (fun reg apart => Function.update_of_ne apart _ _) ?_
      intro recorded entry
      show (Function.update state.registers dst value dst).toNat = _
      rw [Function.update_self]
      exact frameFact_sound coherent entry checked
    · cases ran
  all_goals
    first
    | exact holds.update regions
        (fun reg apart => others reg (fun same => apart (Option.some.inj same).symm))
        (fun _ impossible => by cases impossible)
    | intro reg fact recorded
      rw [regions, others reg (by simp [Instr.destination?])]
      exact holds reg fact recorded

/-! ## Merges and loops -/

/-- The facts at a control-flow merge: the facts both sides agree on. -/
def join (left right : OffsetFacts) : OffsetFacts := fun reg => if left reg = right reg then left reg else none

/-- The merged facts hold whichever side was taken. -/
theorem Holds.join {left right : OffsetFacts} {state : State}
    (taken : left.Holds state ∨ right.Holds state) : (left.join right).Holds state := by
  intro reg fact recorded
  unfold OffsetFacts.join at recorded
  split at recorded
  · rename_i agree
    rcases taken with holds | holds
    · exact holds reg fact recorded
    · exact holds reg fact (agree ▸ recorded)
  · cases recorded

/-- The write policy that allows exactly the registers without a fact, and every store. -/
def policy (facts : OffsetFacts) : WritePolicy.Policy := ⟨fun reg => (facts reg).isNone, fun _ _ _ => true⟩

/-- Offset facts are closed under the writes their policy allows, every store and fuel accounting. -/
theorem closed (facts : OffsetFacts) : WritePolicy.Closed facts.policy facts.Holds := by
  refine ⟨?_, fun _ _ _ _ _ _ holds _ _ => holds, fun _ _ holds => holds⟩
  intro state register value holds allowed reg fact recorded
  by_cases same : reg = register
  · subst same
    simp [policy, recorded] at allowed
  · show (Function.update state.registers register value reg).toNat = _
    rw [Function.update_of_ne same]
    exact holds reg fact recorded

/-- The facts with every register a statement may write forgotten. -/
def forgetWrites (facts : OffsetFacts) (code : Stmt) : OffsetFacts := fun reg =>
  if writes code reg then none else facts reg

theorem forgetWrites_accepts (facts : OffsetFacts) (code : Stmt) :
    (facts.forgetWrites code).policy.accepts code = true :=
  accepts_of_writes _ code (fun reg written => by simp [policy, forgetWrites, written]) (fun _ _ _ => rfl)

theorem Holds.forgetWrites {facts : OffsetFacts} {state : State} (holds : facts.Holds state) (code : Stmt) :
    (facts.forgetWrites code).Holds state := by
  intro reg fact recorded
  unfold OffsetFacts.forgetWrites at recorded
  split at recorded
  · cases recorded
  · exact holds reg fact recorded

/-- The facts through a statement that continues: transfer through each instruction, merge at
branches, and forget at a bounded loop every register the loop may write. -/
def through (facts : OffsetFacts) : Stmt → OffsetFacts
  | .instruction code => facts.transfer code
  | .seq first second => (facts.through first).through second
  | .branch _ yes no => (facts.through yes).join (facts.through no)
  | .counted index bound cap body => facts.forgetWrites (.counted index bound cap body)
  | .early index bound continuation cap body =>
      facts.forgetWrites (.early index bound continuation cap body)
  | _ => facts

/-- **Soundness for statements**: when a statement continues from a state where the facts hold and
the descriptors are coherent, the facts through it hold of the state it continues with. -/
theorem Holds.through {facts : OffsetFacts} {state following : State} {code : Stmt}
    (holds : facts.Holds state) (coherent : FrameWords.Coherent state)
    (ran : execute state code = .continuing following) : (facts.through code).Holds following := by
  induction code generalizing facts state following with
  | skip =>
    cases ran
    exact holds
  | ret => cases ran
  | fund units =>
    simp only [execute, WordExecution.fund] at ran
    split at ran
    · cases ran
    · cases ran
      exact holds
  | instruction code => exact holds.transfer coherent (instruction_of_continuing ran)
  | seq first second firstIH secondIH =>
    simp only [execute] at ran
    cases started : execute state first with
    | continuing middle =>
      rw [started] at ran
      have middleCoherent := FrameWords.coherent_preserved state first coherent
      rw [started] at middleCoherent
      exact secondIH (firstIH holds coherent started) middleCoherent ran
    | returned =>
      rw [started] at ran
      cases ran
  | branch condition yes no yesIH noIH =>
    simp only [execute] at ran
    split at ran
    · exact Holds.join (Or.inl (yesIH holds coherent ran))
    · split at ran
      · exact Holds.join (Or.inr (noIH holds coherent ran))
      · cases ran
  | counted index bound cap body _ =>
    have kept := ((facts.forgetWrites (.counted index bound cap body)).closed.execute
      (forgetWrites_accepts facts (.counted index bound cap body))
      (holds.forgetWrites (.counted index bound cap body)))
    rw [ran] at kept
    exact kept
  | early index bound continuation cap body _ =>
    have kept := ((facts.forgetWrites (.early index bound continuation cap body)).closed.execute
      (forgetWrites_accepts facts (.early index bound continuation cap body))
      (holds.forgetWrites (.early index bound continuation cap body)))
    rw [ran] at kept
    exact kept

end OffsetFacts

namespace Controls

open OffsetFacts

/-- Load region 0's base into `v3` from its descriptor, then form `v4 := v3 + 8`. -/
def formed : Stmt :=
  .seq (.instruction (.loadFrame .pointer 3 (FrameWords.pointerSlot 0)))
    (.instruction (.address 0 4 3 none 0 8))

/-- **The fact of a formed pointer**: `v3` is region 0's base and `v4` lies 8 bytes past it. -/
theorem formed_facts :
    empty.through formed 3 = some ⟨0, 0⟩ ∧ empty.through formed 4 = some ⟨0, 8⟩ := by
  decide

/-- **An indexed ADDR forgets the fact**: `v4 := v3 + v5·8` has no offset fact, since its offset
depends on `v5`. -/
theorem indexed_forgets :
    empty.through (.seq (.instruction (.loadFrame .pointer 3 (FrameWords.pointerSlot 0)))
      (.instruction (.address 0 4 3 (some 5) 3 0))) 4 = none := by
  decide

/-- **A narrowing move forgets the fact**: a `U32Z` move may change the word. -/
theorem narrowing_move_forgets :
    empty.through (.seq formed (.instruction (.move .u32z 6 4))) 6 = none ∧
      empty.through (.seq formed (.instruction (.move .u64 6 4))) 6 = some ⟨0, 8⟩ := by
  decide

/-- **Merges keep only agreeing facts**: two branches forming `v4` at offsets 8 and 16 leave no fact,
while `v3`, the same on both, keeps its fact. -/
theorem merge_forgets_disagreement :
    empty.through (.seq (.instruction (.loadFrame .pointer 3 (FrameWords.pointerSlot 0)))
      (.branch 1 (.instruction (.address 0 4 3 none 0 8)) (.instruction (.address 0 4 3 none 0 16)))) 4 = none ∧
    empty.through (.seq (.instruction (.loadFrame .pointer 3 (FrameWords.pointerSlot 0)))
      (.branch 1 (.instruction (.address 0 4 3 none 0 8)) (.instruction (.address 0 4 3 none 0 16)))) 3 =
        some ⟨0, 0⟩ := by
  decide

end Controls

end Mettapedia.Machines.TIsa.PointerOffsets
