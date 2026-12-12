module

public import Mettapedia.Logic.TierZero.Adequacy.MicromathTransport

/-! # Uncached Tier-0 frames, round-trip decoding, and executable slot compilation for Micromath

This module complements `MicromathTransport` with:
1. Uncached frame compilation (`compileBlocks`, `toFrames?`, `frames_of_certificate`),
   which expands shared parents on each use and runs on `Scoped.Frames.exec` with an empty library.
2. Exact decoding from scoped DAGs (`fromDAG?`), linked flat tapes (`fromFlat?`), and
   completed uncached frame scripts (`fromFrames?`) back to verified Micromath certificates.
3. Bidirectional compilation (`toInstructions?`, `toInstructions_sound`) from any
   axiom-free verified Micromath Tier-0 certificate—including authored fresh definitions
   and opaque allocations—back into an executable `InstructionSemantics.Instruction` stream.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MicromathTransport

open Mettapedia.Languages.Micromath
open Mettapedia.Languages.Micromath.ModelExtension
open Mettapedia.Languages.Micromath.InstructionSemantics
open Mettapedia.Logic
open TierZero.Scoped

abbrev Tape := List (Frames.Command (RuleRequest × Claim))
abbrev Block := Claim × Tape

/-! ## Uncached frame compilation -/

section UncachedFrames

variable (H : DeclHistory) (axioms : List Claim)

private theorem fetch_map {X Y : Type} (f : X → Y) (store : Array X) (ids : List Nat) :
    DerivationGraph.lookupPremises (store.map f) ids =
      (DerivationGraph.lookupPremises store ids).map (List.map f) := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    cases h : store[i]? <;> cases t : DerivationGraph.lookupPremises store ids <;>
      simp [DerivationGraph.lookupPremises, ih, h, t, Option.bind]

def call (r : Receipt) (children : List Block) : Tape :=
  .enter (.inference (.applyRule (r.witness, r.conclusion))) ::
    (children.flatMap Prod.snd ++ [.ret])

def compileBlocks : Array Block → List Receipt → Option (Array Block)
  | cache, [] => some cache
  | cache, r :: rs => do
    let children ← DerivationGraph.lookupPremises cache r.parents
    if r.witness.isInstance H axioms (children.map Prod.fst) r.conclusion then
      compileBlocks (cache.push (r.conclusion, call r children)) rs
    else none

theorem compileBlocks_cache (cache : Array Block) (rs : List Receipt) :
    (compileBlocks H axioms cache rs).map (Array.map Prod.fst) =
      DerivationGraph.replayFrom (ruleWitness H axioms) (cache.map Prod.fst) rs := by
  induction rs generalizing cache with
  | nil => rfl
  | cons r rs ih =>
    change _ = (r.replay (ruleWitness H axioms) (cache.map Prod.fst)).bind
      (fun mid => DerivationGraph.replayFrom (ruleWitness H axioms) mid rs)
    unfold DerivationGraph.Node.replay
    rw [fetch_map]
    cases found : DerivationGraph.lookupPremises cache r.parents with
    | none => simp [compileBlocks, found, Option.bind]
    | some children =>
      cases ok : r.witness.isInstance H axioms (children.map Prod.fst) r.conclusion with
      | false => simp [compileBlocks, found, Option.bind, ruleWitness, ok]
      | true =>
        simpa [compileBlocks, found, Option.bind, ruleWitness, ok] using
          ih (cache.push (r.conclusion, call r children))

private def Solves (b : Block) := ∀ siblings rest,
  Frames.exec (T := theory H axioms) [] ((closed H axioms b.1 :: siblings) :: rest) b.2 =
    some (siblings :: rest)

private theorem serve (bs : List Block) (valid : ∀ b ∈ bs, Solves H axioms b)
    (rest : Frames.Stack (theory H axioms)) :
    Frames.exec [] ((bs.map (fun b => closed H axioms b.1)) :: rest) (bs.flatMap Prod.snd) =
      some ([] :: rest) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.map_cons]
    rw [Frames.exec_append (T := theory H axioms)]
    rw [valid b List.mem_cons_self _ rest]
    exact ih (fun x m => valid x (List.mem_cons_of_mem _ m))

private theorem call_solves (r : Receipt) (bs : List Block) (valid : ∀ b ∈ bs, Solves H axioms b)
    (ok : r.witness.isInstance H axioms (bs.map Prod.fst) r.conclusion = true) :
    Solves H axioms (r.conclusion, call r bs) := by
  obtain ⟨parentEq, legal⟩ := (RuleRequest.isInstance_eq_true_iff ..).mp ok
  have yes := (RuleRequest.outputSameB_eq_true_iff H axioms r.witness r.conclusion).mpr legal
  intro siblings rest
  have hp : Frames.premises (T := theory H axioms) [] (closed H axioms r.conclusion)
        (.inference (.applyRule (r.witness, r.conclusion))) =
      some (bs.map (fun b => closed H axioms b.1)) := by
    simp [Frames.premises, theory, presentation, under, closed, yes, parentEq.symm,
      List.map_map, Function.comp_def]
  change Frames.exec (T := theory H axioms) [] _ (.enter _ :: (bs.flatMap Prod.snd ++ [.ret])) = _
  change ((Frames.premises (T := theory H axioms) [] (closed H axioms r.conclusion)
      (.inference (.applyRule (r.witness, r.conclusion)))).map
      (fun qs => qs :: siblings :: rest)).bind
      (fun st => Frames.exec (T := theory H axioms) [] st (bs.flatMap Prod.snd ++ [.ret])) = _
  rw [hp]
  simp only [Option.map_some, Option.bind_some]
  rw [Frames.exec_append (T := theory H axioms), serve H axioms bs valid]; rfl

private theorem all_solve {cache out : Array Block} {rs : List Receipt}
    (valid : ∀ b ∈ cache, Solves H axioms b) (done : compileBlocks H axioms cache rs = some out) :
    ∀ b ∈ out, Solves H axioms b := by
  induction rs generalizing cache with
  | nil => cases done; exact valid
  | cons r rs ih =>
    cases found : DerivationGraph.lookupPremises cache r.parents with
    | none => simp [compileBlocks, found] at done
    | some bs =>
      cases ok : r.witness.isInstance H axioms (bs.map Prod.fst) r.conclusion with
      | false => simp [compileBlocks, found, ok] at done
      | true =>
        apply ih (cache := cache.push (r.conclusion, call r bs)) _
          (by simpa [compileBlocks, found, ok] using done)
        intro b m
        rcases Array.mem_push.mp m with old | rfl
        · exact valid _ old
        · exact call_solves H axioms r bs
            (fun b m => valid _ (DerivationGraph.lookupPremises_mem cache found b m)) ok

def toFrames? (cert : Certificate) (claim : Claim) : Option Tape := do
  let cache ← compileBlocks H axioms #[] cert.1
  let b ← cache[cert.2]?
  if b.1 = claim then some (b.2 ++ [.ret]) else none

/-- A Micromath certificate checks iff its uncached frame tape compiles and executes cleanly. -/
theorem frames_of_certificate (cert : Certificate) (claim : Claim) :
    checkCertificate H axioms claim cert = true ↔
      ∃ cs, toFrames? H axioms cert claim = some cs ∧
        Frames.exec (T := theory H axioms) [] [[closed H axioms claim]] cs = some [] := by
  rw [checkCertificate_eq_true_iff]
  have transported := compileBlocks_cache H axioms #[] cert.1
  simp only [Array.map_empty] at transported
  change _ = DerivationGraph.replay (ruleWitness H axioms) cert.1 at transported
  cases h : compileBlocks H axioms #[] cert.1 with
  | none => simp [h] at transported; simp [toFrames?, h, ← transported]
  | some out =>
    simp [h] at transported
    have lookupEq : (out.map Prod.fst)[cert.2]? = out[cert.2]?.map Prod.fst := Array.getElem?_map ..
    cases atRoot : out[cert.2]? with
    | none => simp [toFrames?, h, atRoot, ← transported, lookupEq]
    | some b =>
      obtain ⟨a, tape⟩ := b
      by_cases same : a = claim
      · subst a
        have good := all_solve H axioms (cache := #[]) (by simp) h _
          (Array.mem_of_getElem? atRoot) [] []
        refine ⟨fun _ => ⟨tape ++ [.ret], by simp [toFrames?, h, atRoot], ?_⟩, fun _ => ?_⟩
        · rw [Frames.exec_append (T := theory H axioms), good]; rfl
        · exact ⟨_, transported.symm, by simp [lookupEq, atRoot]⟩
      · simp [toFrames?, h, atRoot, same, ← transported, lookupEq]

/-- Total command count for cited frame execution of a receipt list. -/
def citedCommandCount (rs : List Receipt) : Nat :=
  rs.foldl (fun acc r => acc + (frameCall r).length) 0

/-! ## Round-trip decoding from scoped DAG, flat machine, and uncached frames -/

def nodeId : Kid → Option Nat
  | .node i => some i
  | .hyp _ => none

private theorem parent_ids (ids : List Nat) : (ids.map Kid.node).mapM nodeId = some ids := by
  induction ids with
  | nil => rfl
  | cons i is ih => simp [List.mapM_cons, nodeId, ih]

def readRow (n : Node (presentation (theory H axioms))) (origin : Origin) : Option Receipt :=
  match n with
  | (.applyRule (request, claim), [], kids) =>
    (kids.mapM nodeId).map fun parents => ⟨claim, request, parents, origin⟩
  | _ => none

def readGraph : Graph (theory H axioms) → List Origin → Option (List Receipt)
  | [], [] => some []
  | n :: ns, o :: os => do
    let r ← readRow H axioms n o
    let rest ← readGraph ns os
    return r :: rest
  | _, _ => none

theorem read_encoded (rs : List Receipt) :
    readGraph H axioms (graph H axioms rs) (rs.map (fun r : Receipt => r.origin)) = some rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change (do
      let first ← readRow H axioms (row H axioms r) r.origin
      let rest ← readGraph H axioms (graph H axioms rs) (rs.map (fun r : Receipt => r.origin))
      pure (first :: rest)) = _
    have head : readRow H axioms (row H axioms r) r.origin = some r := by
      change ((r.parents.map Kid.node).mapM nodeId).map _ = _
      rw [parent_ids]; rfl
    rw [head, ih]; rfl

private theorem parent_shape (kids : List Kid) (ids : List Nat) (ok : kids.mapM nodeId = some ids) :
    ids.map Kid.node = kids := by
  induction kids generalizing ids with
  | nil => cases ok; rfl
  | cons k ks ih =>
    cases k with
    | hyp => simp [List.mapM_cons, nodeId] at ok
    | node i =>
      cases tail : ks.mapM nodeId with
      | none => simp [List.mapM_cons, nodeId, tail] at ok
      | some is =>
        simp [List.mapM_cons, nodeId, tail] at ok
        subst ids; simp [ih is tail]

theorem graph_of_read {g : Graph (theory H axioms)} {os : List Origin} {rs : List Receipt}
    (ok : readGraph H axioms g os = some rs) :
    graph H axioms rs = g ∧ rs.map (·.origin) = os := by
  induction g generalizing os rs with
  | nil => cases os <;> cases ok; exact ⟨rfl, rfl⟩
  | cons n ns ih =>
    cases os with
    | nil => contradiction
    | cons o os =>
      obtain ⟨head, first, part⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨tail, last, eq⟩ := Option.bind_eq_some_iff.mp part
      obtain rfl := Option.some.inj eq
      obtain ⟨reason, ctx, kids⟩ := n
      cases ctx with
      | cons impossible => cases impossible
      | nil =>
        cases reason with
        | localAt => contradiction
        | applyRule w =>
          obtain ⟨req, claim⟩ := w
          change (kids.mapM nodeId).map _ = some head at first
          obtain ⟨ids, checked, rfl⟩ := Option.map_eq_some_iff.mp first
          obtain ⟨agrees, origins⟩ := ih last
          constructor
          · change row H axioms ⟨claim, req, ids, o⟩ :: graph H axioms tail = _
            rw [agrees]; simp [row, parent_shape kids ids checked]
          · exact congrArg (List.cons o) origins

def resolveTape (keys : List (Flat.Key (theory H axioms))) :
    List Flat.Instruction → Option (Graph (theory H axioms))
  | [] => some []
  | (i, parents) :: tail => do
    let (why, ctx) ← keys[i]?
    let g ← resolveTape keys tail
    return (why, ctx, parents) :: g

theorem resolve_linked {keys tape g} (link : Flat.Linked (theory H axioms) keys tape g) :
    resolveTape H axioms keys tape = some g := by
  induction link with
  | nil => rfl
  | cons get _ ih => simp [resolveTape, get, ih]

def certify? (claim : Claim) (cert : Certificate) : Option Certificate :=
  if checkCertificate H axioms claim cert then some cert else none

theorem certify_checked {claim : Claim} {candidate cert : Certificate}
    (ok : certify? H axioms claim candidate = some cert) :
    checkCertificate H axioms claim cert = true := by
  unfold certify? at ok
  split at ok
  · cases ok; assumption
  · contradiction

def fromDAG? (g : Graph (theory H axioms)) (origins : List Origin) (root : Kid) (claim : Claim) :
    Option Certificate := do
  let i ← nodeId root
  let rows ← readGraph H axioms g origins
  certify? H axioms claim (rows, i)

def fromFlat? (keys : List (Flat.Key (theory H axioms))) (tape : List Flat.Instruction)
    (origins : List Origin) (root : Kid) (claim : Claim) : Option Certificate := do
  let g ← resolveTape H axioms keys tape
  fromDAG? H axioms g origins root claim

theorem graph_round_trip (cert : Certificate) (claim : Claim) :
    fromDAG? H axioms (graph H axioms cert.1) (cert.1.map (·.origin)) (.node cert.2) claim =
      certify? H axioms claim cert := by
  simp [fromDAG?, nodeId, read_encoded]

theorem flat_round_trip {keys tape g} (link : Flat.Linked (theory H axioms) keys tape g)
    (origins : List Origin) (root : Kid) (claim : Claim) :
    fromFlat? H axioms keys tape origins root claim = fromDAG? H axioms g origins root claim := by
  simp [fromFlat?, resolve_linked H axioms link]

structure Pending where
  request : RuleRequest
  claim : Claim
  parentsRev : List Nat

def reify (origin : Nat → Origin) :
    Tape → List Pending → Array Receipt → Option Certificate
  | .enter (.inference (.applyRule (r, c))) :: cs, stack, cache =>
      reify origin cs (⟨r, c, []⟩ :: stack) cache
  | .ret :: cs, frame :: stack, cache => do
      let i := cache.size
      let next := cache.push ⟨frame.claim, frame.request, frame.parentsRev.reverse, origin i⟩
      match stack with
      | [] => match cs with
        | [.ret] => some (next.toList, i)
        | _ => none
      | parent :: rest =>
          reify origin cs ({ parent with parentsRev := i :: parent.parentsRev } :: rest) next
  | _, _, _ => none

def fromFrames? (tape : Tape) (origin : Nat → Origin) (claim : Claim) : Option Certificate := do
  guard (Frames.exec (T := theory H axioms) [] [[closed H axioms claim]] tape = some [])
  let cert ← reify origin tape [] #[]
  certify? H axioms claim cert

theorem fromFrames_checked {tape : Tape} {origin : Nat → Origin} {claim : Claim} {cert : Certificate}
    (ok : fromFrames? H axioms tape origin claim = some cert) :
    checkCertificate H axioms claim cert = true := by
  obtain ⟨_, _, certified⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c, _, checked⟩ := Option.bind_eq_some_iff.mp certified
  exact certify_checked H axioms checked

end UncachedFrames

/-! ## Bidirectional compilation from Tier-0 certificates back to `InstructionSemantics` -/

/-- Emit Micromath `opaque`/`define` instructions for `H`, storing definition `k` at slot `k`. -/
def declPreambleFrom : Nat → DeclHistory → List Instruction
  | _, [] => []
  | k, .opaque :: rest => .opaque :: declPreambleFrom (k + 1) rest
  | k, .define f x y :: rest => .define f x y k :: declPreambleFrom (k + 1) rest

def declPreamble (H : DeclHistory) : List Instruction :=
  declPreambleFrom 0 H

theorem declPreambleFrom_run (k₀ : Nat) (H : DeclHistory) (s : InstructionSemantics.State)
    (wf : DeclHistory.wfFrom s.frontier H = true) :
    ∃ s', (declPreambleFrom k₀ H).foldlM InstructionSemantics.step s = some s' ∧
      s'.frontier = H.length + s.frontier ∧
      (∀ j, j < k₀ → s'.slot j = s.slot j) ∧
      (∀ j f x y, H[j]? = some (.define f x y) →
        s'.slot (k₀ + j) = ModelExtension.definition (j + s.frontier) f x y) := by
  induction H generalizing k₀ s with
  | nil =>
    refine ⟨s, rfl, by simp, fun _ _ => rfl, ?_⟩
    intro j f x y h; simp at h
  | cons op rest ih =>
    simp only [DeclHistory.wfFrom, Bool.and_eq_true] at wf
    cases op with
    | «opaque» =>
      let s1 : InstructionSemantics.State := { s with frontier := s.frontier + 1 }
      obtain ⟨s', runRest, frontEq, keepOld, defSlots⟩ := ih (k₀ + 1) s1 wf.2
      refine ⟨s', ?_, ?_, ?_, ?_⟩
      · simpa [declPreambleFrom, List.foldlM, InstructionSemantics.step, s1] using runRest
      · simp only [List.length_cons, s1] at frontEq ⊢; omega
      · intro j hj
        exact keepOld j (Nat.lt_succ_of_lt hj)
      · intro j f x y found
        cases j with
        | zero => simp at found
        | succ j =>
          simp only [List.getElem?_cons_succ] at found
          have h1 : k₀ + (j + 1) = (k₀ + 1) + j := by omega
          have h2 : j + 1 + s.frontier = j + s1.frontier := by simp [s1]; omega
          rw [h1, h2]
          exact defSlots j f x y found
    | define f x y =>
      obtain ⟨hf, hx, hy⟩ := of_decide_eq_true wf.1
      let s1 : InstructionSemantics.State :=
        ⟨s.frontier + 1, Function.update s.slot k₀ (ModelExtension.definition s.frontier f x y)⟩
      have stepOne : InstructionSemantics.step s (.define f x y k₀) = some s1 := by
        simp [InstructionSemantics.step, hf, hx, hy, s1]
      obtain ⟨s', runRest, frontEq, keepOld, defSlots⟩ := ih (k₀ + 1) s1 wf.2
      refine ⟨s', ?_, ?_, ?_, ?_⟩
      · simpa [declPreambleFrom, List.foldlM, stepOne] using runRest
      · simp only [List.length_cons, s1] at frontEq ⊢; omega
      · intro j hj
        have hkeep := keepOld j (Nat.lt_succ_of_lt hj)
        simpa [s1, Function.update_of_ne (Nat.ne_of_lt hj)] using hkeep
      · intro j f' x' y' found
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, DeclOp.define.injEq] at found
          obtain ⟨rfl, rfl, rfl⟩ := found
          have hkeep := keepOld k₀ (Nat.lt_succ_self k₀)
          simpa [s1, Function.update] using hkeep
        | succ j =>
          simp only [List.getElem?_cons_succ] at found
          have h1 : k₀ + (j + 1) = (k₀ + 1) + j := by omega
          have h2 : j + 1 + s.frontier = j + s1.frontier := by simp [s1]; omega
          rw [h1, h2]
          exact defSlots j f' x' y' found

/-- Compile one axiom-free receipt into zero or one Micromath instructions, updating the receipt-to-slot map. -/
def compileReceiptStep (nextSlot : Nat) (slotOf : Array Nat) (r : Receipt) :
    Option (List Instruction × Nat × Array Nat) :=
  match r.witness with
  | .assumption _ => none
  | .proj1 x y => some ([.infer (.proj1 x y) nextSlot], nextSlot + 1, slotOf.push nextSlot)
  | .proj2 x y => some ([.infer (.proj2 x y) nextSlot], nextSlot + 1, slotOf.push nextSlot)
  | .refl a => some ([.infer (.refl a) nextSlot], nextSlot + 1, slotOf.push nextSlot)
  | .sub1 _ _ _ _ =>
      match r.parents with
      | [p0, p1, p2, p3] => do
          let s0 ← slotOf[p0]?
          let s1 ← slotOf[p1]?
          let s2 ← slotOf[p2]?
          let s3 ← slotOf[p3]?
          some ([.infer (.subst1 s0 s1 s2 s3) nextSlot], nextSlot + 1, slotOf.push nextSlot)
      | _ => none
  | .sub2 _ _ _ _ =>
      match r.parents with
      | [p0, p1, p2, p3] => do
          let s0 ← slotOf[p0]?
          let s1 ← slotOf[p1]?
          let s2 ← slotOf[p2]?
          let s3 ← slotOf[p3]?
          some ([.infer (.subst2 s0 s1 s2 s3) nextSlot], nextSlot + 1, slotOf.push nextSlot)
      | _ => none
  | .definition k =>
      some ([], nextSlot, slotOf.push k)

def compileReceiptsFrom (nextSlot : Nat) (slotOf : Array Nat) :
    List Receipt → Option (List Instruction × Array Nat)
  | [] => some ([], slotOf)
  | r :: rs => do
      let (ops1, nextSlot', slotOf') ← compileReceiptStep nextSlot slotOf r
      let (ops2, finalMap) ← compileReceiptsFrom nextSlot' slotOf' rs
      some (ops1 ++ ops2, finalMap)

/-- Compile a checked axiom-free Tier-0 certificate `(H, cert)` into executable Micromath
slot instructions plus the destination slot holding the root claim. -/
def toInstructions? (H : DeclHistory) (cert : Certificate) : Option (List Instruction × Nat) := do
  guard H.wf
  let (bodyOps, slotMap) ← compileReceiptsFrom H.length #[] cert.1
  let destSlot ← slotMap[cert.2]?
  some (declPreamble H ++ bodyOps, destSlot)

private structure ReceiptCompileInv (H : DeclHistory) (s : InstructionSemantics.State)
    (nextSlot : Nat) (slotOf : Array Nat) (cache : Array Claim) : Prop where
  frontierEq : s.frontier = H.frontier
  slotBase : H.length ≤ nextSlot
  defsPresent : ∀ k f x y, H[k]? = some (.define f x y) →
    s.slot k = ModelExtension.definition (k + 1) f x y
  sizeEq : slotOf.size = cache.size
  entries : ∀ (i : Nat) (hi : i < cache.size),
    slotOf[i]'(sizeEq ▸ hi) < nextSlot ∧ s.slot (slotOf[i]'(sizeEq ▸ hi)) = cache[i]

private theorem inv_push_infer {H : DeclHistory} {s : InstructionSemantics.State}
    {nextSlot : Nat} {slotOf : Array Nat} {cache : Array Claim}
    (inv : ReceiptCompileInv H s nextSlot slotOf cache) (c : Claim) :
    ReceiptCompileInv H { s with slot := Function.update s.slot nextSlot c }
      (nextSlot + 1) (slotOf.push nextSlot) (cache.push c) := by
  refine ⟨inv.frontierEq, Nat.le_succ_of_le inv.slotBase, ?_, by simp [inv.sizeEq], ?_⟩
  · intro k f x y found
    have klt : k < H.length := (List.getElem?_eq_some_iff.mp found).1
    have kne : k ≠ nextSlot := by have := inv.slotBase; omega
    simp [Function.update_of_ne kne, inv.defsPresent k f x y found]
  · intro i hi
    rw [Array.size_push] at hi
    by_cases hlt : i < cache.size
    · have hlt' : i < slotOf.size := inv.sizeEq ▸ hlt
      obtain ⟨slt, sval⟩ := inv.entries i hlt
      have sne : slotOf[i] ≠ nextSlot := Nat.ne_of_lt slt
      simp only [Array.getElem_push_lt hlt', Array.getElem_push_lt hlt]
      exact ⟨Nat.lt_succ_of_lt slt, by simp [Function.update_of_ne sne, sval]⟩
    · have heq : i = cache.size := by omega
      subst heq
      have hsz : cache.size = slotOf.size := inv.sizeEq.symm
      simp only [Array.getElem_push_eq]
      constructor
      · have : (slotOf.push nextSlot)[cache.size]'(by simp [inv.sizeEq]) = nextSlot := by
          simp [hsz]
        rw [this]
        exact Nat.lt_succ_self nextSlot
      · have : (slotOf.push nextSlot)[cache.size]'(by simp [inv.sizeEq]) = nextSlot := by
          simp [hsz]
        rw [this]
        simp [Function.update]

private theorem compileReceiptsFrom_sound {H : DeclHistory}
    {s : InstructionSemantics.State} {nextSlot : Nat} {slotOf : Array Nat}
    {cache outCache : Array Claim} {rs : List Receipt}
    (inv : ReceiptCompileInv H s nextSlot slotOf cache)
    (replayed : DerivationGraph.replayFrom (ruleWitness H []) cache rs = some outCache) :
    ∃ ops finalMap s',
      compileReceiptsFrom nextSlot slotOf rs = some (ops, finalMap) ∧
      ops.foldlM InstructionSemantics.step s = some s' ∧
      ReceiptCompileInv H s' (nextSlot + ops.length) finalMap outCache := by
  induction rs generalizing s nextSlot slotOf cache with
  | nil =>
    cases replayed
    exact ⟨[], slotOf, s, rfl, rfl, by simpa using inv⟩
  | cons r rs ih =>
    cases first : r.replay (ruleWitness H []) cache with
    | none => simp [DerivationGraph.replayFrom, first] at replayed
    | some mid =>
      have rest : DerivationGraph.replayFrom (ruleWitness H []) mid rs = some outCache := by
        simpa [DerivationGraph.replayFrom, first] using replayed
      obtain ⟨ps, found, inst, rfl⟩ :=
        (DerivationGraph.Node.replay_eq_some_iff (ruleWitness H []) cache mid r).mp first
      obtain ⟨psEq, outEq⟩ := (RuleRequest.isInstance_eq_true_iff H [] r.witness ps r.conclusion).mp inst
      cases hw : r.witness with
      | assumption a =>
        simp [hw, RuleRequest.output?] at outEq
      | proj1 x y =>
        simp only [hw, RuleRequest.output?, Option.some.injEq] at outEq
        have hstep : compileReceiptStep nextSlot slotOf r =
            some ([.infer (.proj1 x y) nextSlot], nextSlot + 1, slotOf.push nextSlot) := by
          simp [compileReceiptStep, hw]
        have sNext : InstructionSemantics.step s (.infer (.proj1 x y) nextSlot) =
            some { s with slot := Function.update s.slot nextSlot r.conclusion } := by
          simp [InstructionSemantics.step, Inference.result, outEq]
        obtain ⟨ops2, finalMap, s', comp2, run2, inv2⟩ :=
          ih (inv_push_infer inv r.conclusion) rest
        refine ⟨[.infer (.proj1 x y) nextSlot] ++ ops2, finalMap, s', ?_, ?_, ?_⟩
        · simp [compileReceiptsFrom, hstep, comp2]
        · simpa [List.foldlM, sNext] using run2
        · have hlen : nextSlot + ([Instruction.infer (.proj1 x y) nextSlot] ++ ops2).length =
              nextSlot + 1 + ops2.length := by simp; omega
          rw [hlen]; exact inv2
      | proj2 x y =>
        simp only [hw, RuleRequest.output?, Option.some.injEq] at outEq
        have hstep : compileReceiptStep nextSlot slotOf r =
            some ([.infer (.proj2 x y) nextSlot], nextSlot + 1, slotOf.push nextSlot) := by
          simp [compileReceiptStep, hw]
        have sNext : InstructionSemantics.step s (.infer (.proj2 x y) nextSlot) =
            some { s with slot := Function.update s.slot nextSlot r.conclusion } := by
          simp [InstructionSemantics.step, Inference.result, outEq]
        obtain ⟨ops2, finalMap, s', comp2, run2, inv2⟩ :=
          ih (inv_push_infer inv r.conclusion) rest
        refine ⟨[.infer (.proj2 x y) nextSlot] ++ ops2, finalMap, s', ?_, ?_, ?_⟩
        · simp [compileReceiptsFrom, hstep, comp2]
        · simpa [List.foldlM, sNext] using run2
        · have hlen : nextSlot + ([Instruction.infer (.proj2 x y) nextSlot] ++ ops2).length =
              nextSlot + 1 + ops2.length := by simp; omega
          rw [hlen]; exact inv2
      | refl a =>
        simp only [hw, RuleRequest.output?, Option.some.injEq] at outEq
        have hstep : compileReceiptStep nextSlot slotOf r =
            some ([.infer (.refl a) nextSlot], nextSlot + 1, slotOf.push nextSlot) := by
          simp [compileReceiptStep, hw]
        have sNext : InstructionSemantics.step s (.infer (.refl a) nextSlot) =
            some { s with slot := Function.update s.slot nextSlot r.conclusion } := by
          simp [InstructionSemantics.step, Inference.result, outEq]
        obtain ⟨ops2, finalMap, s', comp2, run2, inv2⟩ :=
          ih (inv_push_infer inv r.conclusion) rest
        refine ⟨[.infer (.refl a) nextSlot] ++ ops2, finalMap, s', ?_, ?_, ?_⟩
        · simp [compileReceiptsFrom, hstep, comp2]
        · simpa [List.foldlM, sNext] using run2
        · have hlen : nextSlot + ([Instruction.infer (.refl a) nextSlot] ++ ops2).length =
              nextSlot + 1 + ops2.length := by simp; omega
          rw [hlen]; exact inv2
      | sub1 cm cu cv cx =>
        simp only [hw, RuleRequest.premises] at psEq
        subst psEq
        simp only [hw, RuleRequest.output?] at outEq
        have hlen4 : r.parents.length = 4 := by
          have := DerivationGraph.lookupPremises_length cache found
          simpa using this.symm
        match hp : r.parents with
        | [p0, p1, p2, p3] =>
          rw [hp] at found
          have h0lt : p0 < cache.size := DerivationGraph.lookupPremises_indices_lt found p0 (by simp)
          have h1lt : p1 < cache.size := DerivationGraph.lookupPremises_indices_lt found p1 (by simp)
          have h2lt : p2 < cache.size := DerivationGraph.lookupPremises_indices_lt found p2 (by simp)
          have h3lt : p3 < cache.size := DerivationGraph.lookupPremises_indices_lt found p3 (by simp)
          have c0 : cache[p0] = cm := by
            have := DerivationGraph.lookupPremises_at found 0 (by simp)
            simp [Array.getElem?_eq_getElem h0lt] at this; exact this
          have c1 : cache[p1] = cu := by
            have := DerivationGraph.lookupPremises_at found 1 (by simp)
            simp [Array.getElem?_eq_getElem h1lt] at this; exact this
          have c2 : cache[p2] = cv := by
            have := DerivationGraph.lookupPremises_at found 2 (by simp)
            simp [Array.getElem?_eq_getElem h2lt] at this; exact this
          have c3 : cache[p3] = cx := by
            have := DerivationGraph.lookupPremises_at found 3 (by simp)
            simp [Array.getElem?_eq_getElem h3lt] at this; exact this
          let s0 := slotOf[p0]'(inv.sizeEq ▸ h0lt)
          let s1 := slotOf[p1]'(inv.sizeEq ▸ h1lt)
          let s2 := slotOf[p2]'(inv.sizeEq ▸ h2lt)
          let s3 := slotOf[p3]'(inv.sizeEq ▸ h3lt)
          have hstep : compileReceiptStep nextSlot slotOf r =
              some ([.infer (.subst1 s0 s1 s2 s3) nextSlot], nextSlot + 1, slotOf.push nextSlot) := by
            simp [compileReceiptStep, hw, hp, Array.getElem?_eq_getElem (inv.sizeEq ▸ h0lt),
              Array.getElem?_eq_getElem (inv.sizeEq ▸ h1lt),
              Array.getElem?_eq_getElem (inv.sizeEq ▸ h2lt),
              Array.getElem?_eq_getElem (inv.sizeEq ▸ h3lt), s0, s1, s2, s3]
          have v0 : s.slot s0 = cm := (inv.entries p0 h0lt).2.trans c0
          have v1 : s.slot s1 = cu := (inv.entries p1 h1lt).2.trans c1
          have v2 : s.slot s2 = cv := (inv.entries p2 h2lt).2.trans c2
          have v3 : s.slot s3 = cx := (inv.entries p3 h3lt).2.trans c3
          have sNext : InstructionSemantics.step s (.infer (.subst1 s0 s1 s2 s3) nextSlot) =
              some { s with slot := Function.update s.slot nextSlot r.conclusion } := by
            simp [InstructionSemantics.step, Inference.result, v0, v1, v2, v3, outEq]
          obtain ⟨ops2, finalMap, s', comp2, run2, inv2⟩ :=
            ih (inv_push_infer inv r.conclusion) rest
          refine ⟨[.infer (.subst1 s0 s1 s2 s3) nextSlot] ++ ops2, finalMap, s', ?_, ?_, ?_⟩
          · simp [compileReceiptsFrom, hstep, comp2]
          · simpa [List.foldlM, sNext] using run2
          · have hlen : nextSlot + ([Instruction.infer (.subst1 s0 s1 s2 s3) nextSlot] ++ ops2).length =
                nextSlot + 1 + ops2.length := by simp; omega
            rw [hlen]; exact inv2
        | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
          simp [hp] at hlen4
      | sub2 cm cu cv cx =>
        simp only [hw, RuleRequest.premises] at psEq
        subst psEq
        simp only [hw, RuleRequest.output?] at outEq
        have hlen4 : r.parents.length = 4 := by
          have := DerivationGraph.lookupPremises_length cache found
          simpa using this.symm
        match hp : r.parents with
        | [p0, p1, p2, p3] =>
          rw [hp] at found
          have h0lt : p0 < cache.size := DerivationGraph.lookupPremises_indices_lt found p0 (by simp)
          have h1lt : p1 < cache.size := DerivationGraph.lookupPremises_indices_lt found p1 (by simp)
          have h2lt : p2 < cache.size := DerivationGraph.lookupPremises_indices_lt found p2 (by simp)
          have h3lt : p3 < cache.size := DerivationGraph.lookupPremises_indices_lt found p3 (by simp)
          have c0 : cache[p0] = cm := by
            have := DerivationGraph.lookupPremises_at found 0 (by simp)
            simp [Array.getElem?_eq_getElem h0lt] at this; exact this
          have c1 : cache[p1] = cu := by
            have := DerivationGraph.lookupPremises_at found 1 (by simp)
            simp [Array.getElem?_eq_getElem h1lt] at this; exact this
          have c2 : cache[p2] = cv := by
            have := DerivationGraph.lookupPremises_at found 2 (by simp)
            simp [Array.getElem?_eq_getElem h2lt] at this; exact this
          have c3 : cache[p3] = cx := by
            have := DerivationGraph.lookupPremises_at found 3 (by simp)
            simp [Array.getElem?_eq_getElem h3lt] at this; exact this
          let s0 := slotOf[p0]'(inv.sizeEq ▸ h0lt)
          let s1 := slotOf[p1]'(inv.sizeEq ▸ h1lt)
          let s2 := slotOf[p2]'(inv.sizeEq ▸ h2lt)
          let s3 := slotOf[p3]'(inv.sizeEq ▸ h3lt)
          have hstep : compileReceiptStep nextSlot slotOf r =
              some ([.infer (.subst2 s0 s1 s2 s3) nextSlot], nextSlot + 1, slotOf.push nextSlot) := by
            simp [compileReceiptStep, hw, hp, Array.getElem?_eq_getElem (inv.sizeEq ▸ h0lt),
              Array.getElem?_eq_getElem (inv.sizeEq ▸ h1lt),
              Array.getElem?_eq_getElem (inv.sizeEq ▸ h2lt),
              Array.getElem?_eq_getElem (inv.sizeEq ▸ h3lt), s0, s1, s2, s3]
          have v0 : s.slot s0 = cm := (inv.entries p0 h0lt).2.trans c0
          have v1 : s.slot s1 = cu := (inv.entries p1 h1lt).2.trans c1
          have v2 : s.slot s2 = cv := (inv.entries p2 h2lt).2.trans c2
          have v3 : s.slot s3 = cx := (inv.entries p3 h3lt).2.trans c3
          have sNext : InstructionSemantics.step s (.infer (.subst2 s0 s1 s2 s3) nextSlot) =
              some { s with slot := Function.update s.slot nextSlot r.conclusion } := by
            simp [InstructionSemantics.step, Inference.result, v0, v1, v2, v3, outEq]
          obtain ⟨ops2, finalMap, s', comp2, run2, inv2⟩ :=
            ih (inv_push_infer inv r.conclusion) rest
          refine ⟨[.infer (.subst2 s0 s1 s2 s3) nextSlot] ++ ops2, finalMap, s', ?_, ?_, ?_⟩
          · simp [compileReceiptsFrom, hstep, comp2]
          · simpa [List.foldlM, sNext] using run2
          · have hlen : nextSlot + ([Instruction.infer (.subst2 s0 s1 s2 s3) nextSlot] ++ ops2).length =
                nextSlot + 1 + ops2.length := by simp; omega
            rw [hlen]; exact inv2
        | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
          simp [hp] at hlen4
      | definition k =>
        simp only [hw, RuleRequest.output?, DeclHistory.definedAt?] at outEq
        cases hwf : H.wf with
        | false => simp [hwf] at outEq
        | true =>
          simp only [hwf, ↓reduceIte] at outEq
          cases atK : H[k]? with
          | none => simp [atK] at outEq
          | some dop =>
            cases dop with
            | «opaque» => simp [atK] at outEq
            | define f x y =>
              simp only [atK, Option.some.injEq] at outEq
              have klt : k < H.length := (List.getElem?_eq_some_iff.mp atK).1
              have inv' : ReceiptCompileInv H s nextSlot (slotOf.push k) (cache.push r.conclusion) := by
                refine ⟨inv.frontierEq, inv.slotBase, inv.defsPresent, by simp [inv.sizeEq], ?_⟩
                intro i hi
                rw [Array.size_push] at hi
                by_cases hlt : i < cache.size
                · have hlt' : i < slotOf.size := inv.sizeEq ▸ hlt
                  simp only [Array.getElem_push_lt hlt', Array.getElem_push_lt hlt]
                  exact inv.entries i hlt
                · have heq : i = cache.size := by omega
                  subst heq
                  have hsz : cache.size = slotOf.size := inv.sizeEq.symm
                  simp only [Array.getElem_push_eq]
                  have hpush : (slotOf.push k)[cache.size]'(by simp [inv.sizeEq]) = k := by
                    simp [hsz]
                  rw [hpush]
                  exact ⟨Nat.lt_of_lt_of_le klt inv.slotBase,
                    (inv.defsPresent k f x y atK).trans outEq⟩
              obtain ⟨ops2, finalMap, s', comp2, run2, inv2⟩ := ih inv' rest
              refine ⟨ops2, finalMap, s', ?_, run2, inv2⟩
              simp [compileReceiptsFrom, compileReceiptStep, hw, comp2]

/-- Any verified axiom-free Micromath Tier-0 certificate compiles back to an executable
`InstructionSemantics` stream producing the exact same frontier and root claim. -/
theorem toInstructions_sound {H : DeclHistory} {cert : Certificate} {claim : Claim}
    (wf : H.wf = true) (checked : checkCertificate H [] claim cert = true) :
    ∃ ops destSlot s,
      toInstructions? H cert = some (ops, destSlot) ∧
      ops.foldlM InstructionSemantics.step InstructionSemantics.initial = some s ∧
      s.frontier = H.frontier ∧
      s.slot destSlot = claim := by
  obtain ⟨outCache, replayed, rootFound⟩ := (checkCertificate_eq_true_iff H [] claim cert).mp checked
  obtain ⟨s0, runPre, frontPre, _, defsPre⟩ :=
    declPreambleFrom_run 0 H InstructionSemantics.initial wf
  have inv0 : ReceiptCompileInv H s0 H.length #[] #[] := by
    refine ⟨frontPre, Nat.le_refl _, ?_, rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    intro k f x y found
    simpa [InstructionSemantics.initial] using defsPre k f x y found
  obtain ⟨bodyOps, finalMap, sFinal, compBody, runBody, invFinal⟩ :=
    compileReceiptsFrom_sound inv0 replayed
  have rootLt : cert.2 < outCache.size := (Array.getElem?_eq_some_iff.mp rootFound).1
  have rootEq : outCache[cert.2] = claim := by
    simpa [Array.getElem?_eq_getElem rootLt] using rootFound
  let destSlot := finalMap[cert.2]'(invFinal.sizeEq ▸ rootLt)
  have mapGet : finalMap[cert.2]? = some destSlot :=
    Array.getElem?_eq_getElem (invFinal.sizeEq ▸ rootLt)
  refine ⟨declPreamble H ++ bodyOps, destSlot, sFinal, ?_, ?_, invFinal.frontierEq, ?_⟩
  · simp [toInstructions?, wf, compBody, mapGet, destSlot]
  · rw [List.foldlM_append]
    simpa [declPreamble, runPre] using runBody
  · exact (invFinal.entries cert.2 rootLt).2.trans rootEq

end Mettapedia.Logic.TierZero.Adequacy.MicromathTransport
