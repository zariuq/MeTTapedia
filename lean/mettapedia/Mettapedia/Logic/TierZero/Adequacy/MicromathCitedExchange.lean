import Mettapedia.Logic.TierZero.Adequacy.MicromathFrames

/-! # Exact exchange of Micromath proof histories

A cited-frame submission contains one complete call per proof node, in publication
order. Each block carries the origin of that node. The call begins with a
Micromath rule request and ends after an ordered sequence of references to
earlier results. The submitted root may precede the last block.
-/

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MicromathTransport

open Mettapedia.Languages.Micromath
open Mettapedia.Languages.Micromath.InstructionSemantics
open Mettapedia.Logic
open TierZero.Scoped

namespace Cited

abbrev Block := Origin × Tape

def toCited (rs : List Receipt) : List Block := rs.map fun r => (r.origin, frameCall r)

def readCitations? : Tape → Option (List Nat)
  | [.ret, .ret] => some []
  | .enter (.citation i) :: .ret :: rest => (readCitations? rest).map (i :: ·)
  | _ => none

def readBlock? : Block → Option Receipt
  | (origin, .enter (.inference (.applyRule (req, claim))) :: tail) =>
    (readCitations? tail).map fun parents => ⟨claim, req, parents, origin⟩
  | _ => none

@[simp] theorem readCitations_citations (ids : List Nat) :
    readCitations? (citations ids) = some ids := by
  induction ids with
  | nil => rfl
  | cons i ids ih => simp [citations, readCitations?, ih]

theorem citations_of_read {cs : Tape} {ids : List Nat} (ok : readCitations? cs = some ids) :
    citations ids = cs := by
  fun_induction readCitations? cs generalizing ids with
  | case1 => cases ok; rfl
  | case2 i rest ih =>
    obtain ⟨tail, parsed, rfl⟩ := Option.map_eq_some_iff.mp ok
    simp [citations, ih parsed]
  | case3 => contradiction

@[simp] theorem readBlock_frameCall (r : Receipt) :
    readBlock? (r.origin, frameCall r) = some r := by
  cases r
  simp [frameCall, readBlock?]

theorem frameCall_of_read {b : Block} {r : Receipt} (ok : readBlock? b = some r) :
    (r.origin, frameCall r) = b := by
  obtain ⟨origin, cs⟩ := b
  cases cs with
  | nil => cases ok
  | cons cmd tail =>
    cases cmd with
    | ret => cases ok
    | enter src =>
      cases src with
      | citation => cases ok
      | inference reason =>
        cases reason with
        | localAt => cases ok
        | applyRule w =>
          obtain ⟨req, claim⟩ := w
          obtain ⟨ids, parsed, rfl⟩ := Option.map_eq_some_iff.mp ok
          simp [frameCall, citations_of_read parsed]

@[simp] theorem read_blocks (rs : List Receipt) :
    (toCited rs).mapM readBlock? = some rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change ((r.origin, frameCall r) :: toCited rs).mapM readBlock? = _
    simp [List.mapM_cons, ih]

theorem blocks_of_read {bs : List Block} {rs : List Receipt} (ok : bs.mapM readBlock? = some rs) :
    toCited rs = bs := by
  induction bs generalizing rs with
  | nil => cases ok; rfl
  | cons b bs ih =>
    simp only [List.mapM_cons] at ok
    obtain ⟨r, hr, tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rows, hrows, eq⟩ := Option.bind_eq_some_iff.mp tail
    obtain rfl := Option.some.inj eq
    exact congrArg₂ List.cons (frameCall_of_read hr) (ih hrows)

/-- Decode the whole submission; every receipt is checked against its exact
prefix, including receipts lying beyond the selected root. -/
def fromCited? (H : DeclHistory) (axioms : List Claim) (bs : List Block)
    (root : Kid) (claim : Claim) : Option Certificate := do
  let .node i := root | none
  let rows ← bs.mapM readBlock?
  certify? H axioms claim (rows, i)

@[simp] theorem roundTrip (H : DeclHistory) (axioms : List Claim) (cert : Certificate) (claim : Claim) :
    fromCited? H axioms (toCited cert.1) (.node cert.2) claim = certify? H axioms claim cert := by
  simp [fromCited?]

theorem fromCited_iff (H : DeclHistory) (axioms : List Claim) (bs : List Block)
    (root : Kid) (claim : Claim) (cert : Certificate) :
    fromCited? H axioms bs root claim = some cert ↔
      bs = toCited cert.1 ∧ root = .node cert.2 ∧ checkCertificate H axioms claim cert = true := by
  constructor
  · intro ok
    cases root with
    | hyp => cases ok
    | node i =>
      obtain ⟨rows, parsed, accepted⟩ := Option.bind_eq_some_iff.mp ok
      unfold certify? at accepted
      split at accepted
      · cases accepted; exact ⟨(blocks_of_read parsed).symm, rfl, by assumption⟩
      · contradiction
  · rintro ⟨rfl, rfl, checked⟩
    simp [certify?, checked]

/-- Execute the submitted command blocks on the scoped frame machine with the
previously checked claims as its citation library. -/
def runBlocks (H : DeclHistory) (axioms : List Claim) : Array Claim → List Block → Option (Array Claim)
  | cache, [] => some cache
  | cache, b :: bs => do
    let r ← readBlock? b
    if Frames.exec (T := theory H axioms) (cache.toList.map (closed H axioms))
        [[closed H axioms r.conclusion]] b.2 = some [] then
      runBlocks H axioms (cache.push r.conclusion) bs
    else none

theorem runBlocks_toCited (H : DeclHistory) (axioms : List Claim) (rs : List Receipt) (cache : Array Claim) :
    runBlocks H axioms cache (toCited rs) = DerivationGraph.replayFrom (ruleWitness H axioms) cache rs := by
  induction rs generalizing cache with
  | nil => rfl
  | cons r rs ih =>
    change runBlocks H axioms cache ((r.origin, frameCall r) :: toCited rs) = _
    simp only [runBlocks, readBlock_frameCall, bind, Option.bind_some, DerivationGraph.replayFrom]
    simp only [frame_call_iff H axioms cache r]
    cases first : r.replay (ruleWitness H axioms) cache with
    | none => simp
    | some next =>
      obtain rfl := DerivationGraph.Node.replay_eq_push _ first
      simpa using ih (cache.push r.conclusion)

theorem accepted_exec {H : DeclHistory} {axioms : List Claim} {bs : List Block}
    {root : Kid} {claim : Claim} {cert : Certificate} (ok : fromCited? H axioms bs root claim = some cert) :
    ∃ cache, runBlocks H axioms #[] bs = some cache ∧ cache[cert.2]? = some claim := by
  obtain ⟨rfl, _, checked⟩ := (fromCited_iff ..).mp ok
  rw [runBlocks_toCited]
  exact (checkCertificate_eq_true_iff ..).mp checked

private theorem runBlocks_parsed {H : DeclHistory} {axioms : List Claim} {bs : List Block}
    {cache out : Array Claim} (ok : runBlocks H axioms cache bs = some out) :
    ∃ rs, bs.mapM readBlock? = some rs := by
  induction bs generalizing cache with
  | nil => exact ⟨[], rfl⟩
  | cons b bs ih =>
    cases parsed : readBlock? b with
    | none => simp [runBlocks, parsed] at ok
    | some row =>
      simp only [runBlocks, parsed, bind, Option.bind_some] at ok
      split at ok
      · obtain ⟨rs, tail⟩ := ih ok
        exact ⟨row :: rs, by simp [List.mapM_cons, parsed, tail]⟩
      · contradiction

/-- Agreement on every submitted list, including malformed return/citation
sequences and any rejected suffix. The execution side runs the cited tape
on the frame machine and looks up the selected physical root in its cache. -/
theorem accepted_iff_exec (H : DeclHistory) (axioms : List Claim) (bs : List Block)
    (root : Nat) (claim : Claim) :
    (fromCited? H axioms bs (.node root) claim).isSome = true ↔
      ∃ cache, runBlocks H axioms #[] bs = some cache ∧ cache[root]? = some claim := by
  constructor
  · intro yes
    obtain ⟨cert, ok⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨_, eq, _⟩ := (fromCited_iff ..).mp ok
    cases Kid.node.inj eq
    exact accepted_exec ok
  · rintro ⟨cache, ran, found⟩
    obtain ⟨rs, parsed⟩ := runBlocks_parsed ran
    have canonical := blocks_of_read parsed
    subst bs
    rw [runBlocks_toCited] at ran
    have checked := (checkCertificate_eq_true_iff H axioms claim (rs, root)).mpr ⟨cache, ran, found⟩
    simp [fromCited?, certify?, checked]

end Cited

namespace Exchange

variable (H : DeclHistory) (axioms : List Claim)

theorem fromDAG_iff (g : Graph (theory H axioms)) (origins : List Origin) (root : Kid)
    (claim : Claim) (cert : Certificate) :
    fromDAG? H axioms g origins root claim = some cert ↔
      g = graph H axioms cert.1 ∧ origins = cert.1.map (·.origin) ∧ root = .node cert.2 ∧
        checkCertificate H axioms claim cert = true := by
  constructor
  · intro ok
    cases root with
    | hyp => cases ok
    | node i =>
      change ((readGraph H axioms g origins).bind fun rows => certify? H axioms claim (rows, i)) = _ at ok
      obtain ⟨rows, parsed, accepted⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨shape, os⟩ := graph_of_read H axioms parsed
      unfold certify? at accepted
      split at accepted
      · cases accepted; exact ⟨shape.symm, os.symm, rfl, by assumption⟩
      · contradiction
  · rintro ⟨rfl, rfl, rfl, checked⟩
    simp [graph_round_trip, certify?, checked]

/-- The canonical flat image visits the key table in order. Decoding the two
lists together needs one comparison per instruction, including the final length check. -/
def readFlatRows : Nat → List (Flat.Key (theory H axioms)) → List Flat.Instruction →
    Option (Graph (theory H axioms))
  | _, [], [] => some []
  | next, (why, ctx) :: keys, (address, parents) :: code =>
    if address = next then
      (readFlatRows (next + 1) keys code).map ((why,ctx,parents) :: ·)
    else none
  | _, _, _ => none

@[simp] theorem readFlatRows_emit (next : Nat) (g : Graph (theory H axioms)) :
    readFlatRows H axioms next (Flat.keysOf _ g) (Flat.emit _ next g) = some g := by
  induction g generalizing next with
  | nil => rfl
  | cons n rest ih =>
    obtain ⟨why, ctx, parents⟩ := n
    simp [Flat.keysOf, Flat.emit, readFlatRows, show ∀ k, readFlatRows H axioms k
      (rest.map fun n => (n.1, n.2.1)) (Flat.emit _ k rest) = some rest from ih]

theorem flatRows_of_read {next : Nat} {keys : List (Flat.Key (theory H axioms))}
    {code : List Flat.Instruction} {g : Graph (theory H axioms)}
    (ok : readFlatRows H axioms next keys code = some g) :
    keys = Flat.keysOf _ g ∧ code = Flat.emit _ next g := by
  induction keys generalizing next code g with
  | nil =>
    cases code <;> cases ok
    exact ⟨rfl,rfl⟩
  | cons k ks ih =>
    obtain ⟨r, ctx⟩ := k
    cases code with
    | nil => cases ok
    | cons i ins =>
      obtain ⟨addr, ps⟩ := i
      unfold readFlatRows at ok
      split at ok
      · rename_i same
        obtain ⟨tail, checked, rfl⟩ := Option.map_eq_some_iff.mp ok
        obtain ⟨rfl, rfl⟩ := ih checked
        subst addr
        exact ⟨rfl,rfl⟩
      · contradiction

/-- A proof exchange has one canonical flat key per receipt. General optimized
flat programs may reuse and reorder keys; their separate execution interface
is `Flat.Linked`. -/
inductive Submission where
  | dag (g : Graph (theory H axioms)) (origins : List Origin) (root : Kid)
  | flat (keys : List (Flat.Key (theory H axioms))) (tape : List Flat.Instruction)
      (origins : List Origin) (root : Kid)
  | cited (blocks : List Cited.Block) (root : Kid)
  deriving DecidableEq

def encode : Backend → Certificate → Submission H axioms
  | .dag, (rs, root) => .dag (graph H axioms rs) (rs.map (·.origin)) (.node root)
  | .flat, (rs, root) =>
    let g := graph H axioms rs
    .flat (Flat.keysOf _ g) (Flat.emit _ 0 g) (rs.map (·.origin)) (.node root)
  | .frames, (rs, root) => .cited (Cited.toCited rs) (.node root)

def Submission.backend : Submission H axioms → Backend
  | .dag .. => .dag
  | .flat .. => .flat
  | .cited .. => .frames

def decode (claim : Claim) : Submission H axioms → Option Certificate
  | .dag g os root => fromDAG? H axioms g os root claim
  | .cited bs root => Cited.fromCited? H axioms bs root claim
  | .flat keys code os root => do
    let g ← readFlatRows H axioms 0 keys code
    fromDAG? H axioms g os root claim

theorem decode_encode (b : Backend) (cert : Certificate) (claim : Claim) :
    decode H axioms claim (encode H axioms b cert) = certify? H axioms claim cert := by
  cases b with
  | dag => exact graph_round_trip H axioms cert claim
  | frames => exact Cited.roundTrip H axioms cert claim
  | flat => simp [encode, decode, graph_round_trip]

theorem decode_iff (p : Submission H axioms) (cert : Certificate) (claim : Claim) :
    decode H axioms claim p = some cert ↔
      p = encode H axioms (p.backend H axioms) cert ∧ checkCertificate H axioms claim cert = true := by
  constructor
  · intro ok
    cases p with
    | dag g os root =>
      obtain ⟨rfl,rfl,rfl,good⟩ := (fromDAG_iff ..).mp ok
      exact ⟨rfl, good⟩
    | cited bs root =>
      obtain ⟨rfl,rfl,good⟩ := (Cited.fromCited_iff ..).mp ok
      exact ⟨rfl, good⟩
    | flat keys code os root =>
      obtain ⟨g, parsed, dag⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨keysOk, codeOk⟩ := flatRows_of_read H axioms parsed
      obtain ⟨rfl,rfl,rfl,good⟩ := (fromDAG_iff ..).mp dag
      exact ⟨by simp [encode, Submission.backend, keysOk, codeOk], good⟩
  · rintro ⟨shape, good⟩
    conv_lhs => rw [shape]
    simp [decode_encode, certify?, good]

/-- Every checked route carries precisely the same witness, ordered parent
addresses, origin, complete row list, and selected physical root. -/
def transport (target : Backend) (claim : Claim) (p : Submission H axioms) : Option (Submission H axioms) :=
  (decode H axioms claim p).map (encode H axioms target)

theorem commute (a b : Backend) (claim : Claim) (p : Submission H axioms) :
    (transport H axioms a claim p).bind (transport H axioms b claim) = transport H axioms b claim p := by
  cases d : decode H axioms claim p with
  | none => simp [transport, d]
  | some cert =>
    have good := ((decode_iff ..).mp d).2
    simp [transport, d, decode_encode, certify?, good]

private instance : DecidableEq Receipt := fun a b =>
  decidable_of_iff (a.conclusion = b.conclusion ∧ a.witness = b.witness ∧
    a.parents = b.parents ∧ a.origin = b.origin) (by cases a; cases b; simp)

theorem round_trip_of_accepted (target : Backend) (claim : Claim) (p : Submission H axioms)
    {cert : Certificate} (accepted : decode H axioms claim p = some cert) :
    (transport H axioms target claim p).bind (transport H axioms (p.backend H axioms) claim) =
      some p := by
  rw [commute, transport, accepted]
  exact congrArg some ((decode_iff ..).mp accepted).1.symm

/-- The selected theory must have an admissible declaration history even if
the particular certificate only uses projection rules. -/
def receive? (claim : Claim) (p : Submission H axioms) : Option Certificate :=
  if H.wf then decode H axioms claim p else none

theorem receive_iff (p : Submission H axioms) (cert : Certificate) (claim : Claim) :
    receive? H axioms claim p = some cert ↔ H.wf = true ∧
      p = encode H axioms (p.backend H axioms) cert ∧ checkCertificate H axioms claim cert = true := by
  cases h : H.wf <;> simp [receive?, h, decode_iff]

/-- Compare every origin, witness and ordered parent occurrence in an authenticated
source journal. Distinct presentations of the same proof share this criterion. -/
def matchesSource (claim : Claim) (reference : Certificate) (p : Submission H axioms) : Bool :=
  match receive? H axioms claim p with
  | none => false
  | some cert => decide (cert = reference)

theorem matchesSource_iff (claim : Claim) (reference : Certificate) (p : Submission H axioms) :
    matchesSource H axioms claim reference p = true ↔
      H.wf = true ∧ p = encode H axioms (p.backend H axioms) reference ∧ checkCertificate H axioms claim reference = true := by
  rw [← receive_iff]
  cases d : receive? H axioms claim p with
  | none => simp [matchesSource, d]
  | some c =>
    simp [matchesSource, d]

/-- Origins have a source when the receiver replays an independent instruction
stream from an admitted state. The conclusion compares every publication and
the selected slot address, even when the last instruction leaves it untouched. -/
theorem source_journal {seed finalState : SlotState} {ops : List Instruction} {b : Backend}
    (admitted : seed.WellFormed) (run : replayStreamFrom b seed ops = some finalState)
    (slot : Nat) (p : Submission finalState.history []) :
    matchesSource finalState.history [] (finalState.slot slot)
      (finalState.journal.toList, finalState.slotAddr slot) p = true ↔
      p = encode finalState.history [] (p.backend finalState.history [])
        (finalState.journal.toList, finalState.slotAddr slot) := by
  have wf := replayStreamFrom_wellFormed admitted run
  have checked := (checkCertificate_eq_true_iff finalState.history [] (finalState.slot slot)
    (finalState.journal.toList, finalState.slotAddr slot)).mpr
      ⟨_, wf.replayed, SlotState.slot_lookup wf slot⟩
  simp [matchesSource_iff, checked, wf.historyWf]

/-- The receiving program selects its trusted source and target slot. A
refused source stream or a different declaration history fails import. -/
def matchesInstructionSource (b : Backend) (seed : SlotState) (ops : List Instruction)
    (slot : Nat) (p : Submission H []) : Bool :=
  match replayStreamFrom b seed ops with
  | none => false
  | some st => decide (st.history = H) &&
      matchesSource H [] (st.slot slot) (st.journal.toList, st.slotAddr slot) p

theorem matchesInstructionSource_iff (b : Backend) (seed : SlotState) (wf : seed.WellFormed)
    (ops : List Instruction) (slot : Nat) (p : Submission H []) :
    matchesInstructionSource H b seed ops slot p = true ↔
      ∃ st, replayStreamFrom b seed ops = some st ∧ st.history = H ∧
        p = encode H [] (p.backend H []) (st.journal.toList, st.slotAddr slot) := by
  cases run : replayStreamFrom b seed ops with
  | none => simp [matchesInstructionSource, run]
  | some st =>
    by_cases same : st.history = H
    · subst H
      simp [matchesInstructionSource, run, source_journal wf run]
    · simp [matchesInstructionSource, run, same]

/-- Modifying even an unused receipt fails source-linked import, although a
different valid proof can derive the same theorem. -/
theorem different_source_refused (b : Backend) (claim : Claim) {source altered : Certificate}
    (different : altered ≠ source) :
    matchesSource H axioms claim source (encode H axioms b altered) = false := by
  cases h : matchesSource H axioms claim source (encode H axioms b altered) with
  | false => rfl
  | true =>
    have ⟨_, same, ok⟩ := (matchesSource_iff ..).mp h
    have rb : (encode H axioms b altered).backend H axioms = b := by cases b <;> rfl
    rw [rb] at same
    have ac : decode H axioms claim (encode H axioms b altered) = some source := by
      rw [same, decode_encode]; simp [certify?, ok]
    rw [decode_encode] at ac
    unfold certify? at ac
    split at ac
    · exact (different (Option.some.inj ac)).elim
    · contradiction

/-- A single future or self reference anywhere in the submitted history causes
refusal, including when a perfectly valid earlier root has already appeared. -/
theorem future_refused (b : Backend) (claim : Claim) (before after : List Receipt) (r : Receipt)
    (root parent : Nat) (cited : parent ∈ r.parents) (future : before.length ≤ parent) :
    decode H axioms claim (encode H axioms b (before ++ r :: after, root)) = none := by
  rw [decode_encode]
  have rejected : DerivationGraph.replay (ruleWitness H axioms) (before ++ r :: after) = none := by
    unfold DerivationGraph.replay
    refine (DerivationGraph.replayFrom_append_eq (ruleWitness H axioms) #[] before (r :: after)).trans ?_
    cases h : DerivationGraph.replayFrom (ruleWitness H axioms) #[] before with
    | none => rfl
    | some mid =>
      have sz : mid.size = before.length :=
        (DerivationGraph.replayFrom_size (ruleWitness H axioms) (nodes := before) h).trans (Nat.zero_add _)
      have fail := DerivationGraph.Node.future_reference_refused (ruleWitness H axioms) mid r cited (sz ▸ future)
      simp [DerivationGraph.replayFrom, fail]
  simp [certify?, checkCertificate, rejected]

/-- Returning to instruction execution preserves precisely the theorem
observation promised by the compiler: root claim and chronological frontier. -/
theorem recompile_checked {cert : Certificate} {p : Submission H []} {claim : Claim}
    (hw : H.wf = true) (accepted : decode H [] claim p = some cert) :
    ∃ ops dest st, toInstructions? H cert = some (ops, dest) ∧
      ops.foldlM InstructionSemantics.step InstructionSemantics.initial = some st ∧
      st.frontier = H.frontier ∧ st.slot dest = claim :=
  toInstructions_sound hw ((decode_iff ..).mp accepted).2

/-- A proof label is evidence about history only after it has been linked to
a source. Relabeling every valid or invalid row leaves mathematical replay unchanged. -/
theorem check_relabel (claim : Claim) (rs : List Receipt) (root : Nat) (f : Origin → Origin) :
    checkCertificate H axioms claim (rs.map (fun r => {r with origin := f r.origin}), root) =
      checkCertificate H axioms claim (rs, root) := by
  have eq (cache : Array Claim) :
      DerivationGraph.replayFrom (ruleWitness H axioms) cache (rs.map fun r => {r with origin := f r.origin}) =
        DerivationGraph.replayFrom (ruleWitness H axioms) cache rs := by
    induction rs generalizing cache with
    | nil => rfl
    | cons r rs ih =>
      have same : DerivationGraph.Node.replay (ruleWitness H axioms) cache {r with origin := f r.origin} =
          r.replay (ruleWitness H axioms) cache := rfl
      simp only [List.map_cons, DerivationGraph.replayFrom, same]
      cases r.replay (ruleWitness H axioms) cache with
      | none => rfl
      | some mid => exact ih mid
  exact congrArg (fun result : Option (Array Claim) => match result with
    | none => false
    | some cache => decide (cache[root]? = some claim)) (eq #[])

/-- Recompilation erases provenance on every stream, including streams on
which the standalone compiler refuses. -/
theorem recompile_relabel (H : DeclHistory) (rs : List Receipt) (root : Nat) (f : Origin → Origin) :
    toInstructions? H (rs.map (fun r => {r with origin := f r.origin}), root) =
      toInstructions? H (rs, root) := by
  have eq (next : Nat) (slots : Array Nat) :
      compileReceiptsFrom next slots (rs.map (fun r => {r with origin := f r.origin})) =
        compileReceiptsFrom next slots rs := by
    induction rs generalizing next slots with
    | nil => rfl
    | cons r rs ih =>
      have same : compileReceiptStep next slots {r with origin := f r.origin} =
          compileReceiptStep next slots r := by cases r; rfl
      simp only [List.map_cons, compileReceiptsFrom, same]
      cases compileReceiptStep next slots r with
      | none => rfl
      | some step =>
        obtain ⟨code, k, table⟩ := step
        simp [ih k table]
  simp [toInstructions?, eq]

/-- Crossing back to executable slot instructions only proceeds after the
submitted certificate has passed the chosen proof receiver. -/
def compileSubmission? (H : DeclHistory) (claim : Claim) (p : Submission H []) :
    Option (List Instruction × Nat) :=
  (decode H [] claim p).bind (toInstructions? H)

theorem compileSubmission_iff {p : Submission H []} {claim : Claim} {ops : List Instruction} {dest : Nat} :
    compileSubmission? H claim p = some (ops, dest) ↔
      ∃ cert, p = encode H [] (p.backend H []) cert ∧ checkCertificate H [] claim cert = true ∧
        toInstructions? H cert = some (ops, dest) := by
  unfold compileSubmission?
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨c, parsed, code⟩
    exact ⟨c, ((decode_iff ..).mp parsed).1, ((decode_iff ..).mp parsed).2, code⟩
  · rintro ⟨c, shape, ok, code⟩
    exact ⟨c, (decode_iff ..).mpr ⟨shape, ok⟩, code⟩

namespace Controls

private def zeroClaim := projectionFirst 0 0
private def projection (label : String) (i : Nat) : Receipt :=
  ⟨zeroClaim, .proj1 0 0, [], (label,i)⟩
private def sub (ids : List Nat) : Receipt :=
  ⟨zeroClaim, .sub1 zeroClaim zeroClaim zeroClaim zeroClaim, ids, ("step",2)⟩
private def suffix : Receipt := ⟨reflexivity 9, .refl 9, [], ("step",3)⟩
private def rows (ids : List Nat) : List Receipt := [projection "step" 0, projection "step" 1, sub ids, suffix]
private def proof : Certificate := (rows [0,1,1,0], 2)

theorem order_multiplicity_and_suffix (b : Backend) :
    matchesSource [] [] zeroClaim proof (encode [] [] b proof) = true ∧
    checkCertificate [] [] zeroClaim (rows [1,0,1,0], 2) = true ∧
    matchesSource [] [] zeroClaim proof (encode [] [] b (rows [1,0,1,0], 2)) = false ∧
    matchesSource [] [] zeroClaim proof (encode [] [] b (proof.1.take 3, 2)) = false ∧
    matchesSource [] [] zeroClaim proof (encode [] [] b (proof.1.set 3 {suffix with origin := ("elsewhere",3)}, 2)) = false := by
  cases b <;> decide +kernel

/-- Supplying a different true theorem in an unused row still changes the history. -/
theorem changed_unused (b : Backend) :
    let alt : Certificate := (proof.1.set 3 (projection "step" 3), 2)
    checkCertificate [] [] zeroClaim alt = true ∧
      matchesSource [] [] zeroClaim proof (encode [] [] b alt) = false := by
  cases b <;> decide +kernel

/-- On the execution interface an extra dictionary key is unobservable. The
canonical certificate receiver detects it even though no instruction selects it. -/
theorem unused_flat_key :
    let g := graph [] [] proof.1
    let T := theory [] []
    let keys := Flat.keysOf T g ++ [(.applyRule (.refl 77, reflexivity 77), [])]
    let tape := Flat.emit T 0 g
    let os := proof.1.map (·.origin)
    (fromFlat? [] [] keys tape os (.node proof.2) zeroClaim).isSome = true ∧
      (decode [] [] zeroClaim (.flat keys tape os (.node proof.2))).isNone = true := by
  decide +kernel

/-- The uncached frame stream only emits work needed by its root. The cited
exchange retains all the other publications as well. -/
theorem unused_uncached_frame_quotient :
    let a : Certificate := ([projection "step" 0], 0)
    let b : Certificate := ([projection "step" 0, suffix], 0)
    (toFrames? [] [] a zeroClaim).isSome = true ∧
      toFrames? [] [] a zeroClaim = toFrames? [] [] b zeroClaim ∧
      Cited.toCited a.1 ≠ Cited.toCited b.1 := by
  decide +kernel

/-- Equal root claims at different published addresses distinguish strong exchange
from mathematical acceptance. -/
theorem different_root :
    let a : Certificate := ([projection "step" 0, projection "step" 1], 0)
    let b : Certificate := (a.1, 1)
    checkCertificate [] [] zeroClaim a = true ∧ checkCertificate [] [] zeroClaim b = true ∧
      matchesSource [] [] zeroClaim a (encode [] [] .flat b) = false := by
  decide +kernel

/-- A valid local inference cannot authorize an ill-founded declaration world. -/
theorem malformed_world :
    let bad : DeclHistory := [.define 999 0 0]
    let c : Certificate := ([projection "step" 0], 0)
    checkCertificate bad [] zeroClaim c = true ∧
      (receive? bad [] zeroClaim (encode bad [] .dag c)).isNone = true ∧
      matchesSource bad [] zeroClaim c (encode bad [] .frames c) = false := by
  decide +kernel

theorem bad_frame_return :
    (Cited.fromCited? [] [] [(("step",0), [.ret])] (.node 0) zeroClaim).isNone = true := by
  decide +kernel

/-- Compiling unchecked fields can produce runnable code for a forged claim.
The checked executable crossing rejects that very submission. -/
theorem forged_instruction_boundary :
    let forged : Certificate := ([{projection "step" 0 with conclusion := reflexivity 97}], 0)
    (toInstructions? [] forged).isSome = true ∧
      (compileSubmission? [] (reflexivity 97) (encode [] [] .dag forged)).isNone = true := by
  decide +kernel

end Controls

end Exchange

end Mettapedia.Logic.TierZero.Adequacy.MicromathTransport
