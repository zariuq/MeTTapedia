module

public import Mettapedia.Logic.TierZero.Adequacy.MicromathIndexedReplay
public import Mettapedia.Logic.TierZero.LeastProofSlice
public import Mettapedia.Logic.TierZero.DeclarationSlice
public import Std.Data.HashSet.Lemmas

/-! # Snapshot-slot authority in a sliced Micromath certificate

The native exchange starts with the built-in default at row zero, then one
assumption per snapshot slot. Equal equations in different slots have distinct
origins. Slicing keeps exactly the assumption occurrences reached from the
chosen root. Their claims suffice to replay the smaller proof.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MicromathTransport.GrantSlice
open Mettapedia.Languages.Micromath
open Mettapedia.Languages.Micromath.ModelExtension
open Mettapedia.Logic
open TierZero

abbrev Payload := Claim × RuleRequest × Origin
abbrev Grant := Nat × Claim

def payload (r : Receipt) : Payload := (r.conclusion, r.witness, r.origin)

def grant? : Payload → Option Grant
  | (_, .assumption c, o) => some (o.2,c)
  | _ => none

def grantsOf (rs : List Receipt) : List Grant := (rs.map payload).filterMap grant?

/-- Bind a snapshot assumption to its actual physical position. The trusted
source supplies the slot vector. Post-snapshot inferences cannot issue grants. -/
def boundAt (slots : Array Claim) (pc : Nat) (r : Receipt) : Bool :=
  if pc = 0 then
    decide (r.conclusion = projectionFirst 0 0 ∧ r.witness = .proj1 0 0 ∧
      r.parents = [] ∧ r.origin = ("micromath.init",0))
  else match slots[pc-1]? with
  | some c => decide (r.conclusion = c ∧ r.witness = .assumption c ∧
      r.parents = [] ∧ r.origin = ("micromath.snapshot",pc-1))
  | none => match r.witness with
    | .assumption _ => false
    | _ => decide (r.origin.1 ≠ "micromath.snapshot")

def boundFrom (slots : Array Claim) : Nat → List Receipt → Bool
  | _, [] => true
  | n, r :: rs => boundAt slots n r && boundFrom slots (n+1) rs

def authorized (slots : Array Claim) (rs : List Receipt) : Bool :=
  decide (slots.size < rs.length) && boundFrom slots 0 rs

theorem grant_at_slot {slots : Array Claim} {pc : Nat} {r : Receipt} {c : Claim}
    (checked : boundAt slots pc r = true) (w : r.witness = .assumption c) :
    r.origin = ("micromath.snapshot", pc-1) ∧ r.origin.2+1 = pc ∧ slots[r.origin.2]? = some c := by
  unfold boundAt at checked
  split at checked
  · simp [w] at checked
  · rename_i nz
    cases index : slots[pc-1]? with
    | none => simp [index, w] at checked
    | some v =>
      simp only [index, decide_eq_true_eq] at checked
      have eq : c = v := RuleRequest.assumption.inj (w.symm.trans checked.2.1)
      subst v
      rw [checked.2.2.2]
      exact ⟨rfl, by simp; omega, index⟩

private theorem grants_authorized {slots : Array Claim} (keep : Nat → Bool) (pc : Nat)
    (rs : List Receipt) (checked : boundFrom slots pc rs = true) :
    ∀ g ∈ (CheckedProofSlice.retained keep pc rs).filterMap grant?, slots[g.1]? = some g.2 := by
  induction rs generalizing pc with
  | nil => simp [CheckedProofSlice.retained]
  | cons r rs ih =>
    simp only [boundFrom, Bool.and_eq_true] at checked
    by_cases h : keep pc
    · simp only [CheckedProofSlice.retained, h, ↓reduceIte]
      intro g member
      rcases List.mem_filterMap.mp member with ⟨x, here, same⟩
      rcases List.mem_cons.mp here with rfl | other
      · change grant? (payload r) = some g at same
        cases w : r.witness <;> simp [grant?, payload, w] at same
        subst g
        exact (grant_at_slot checked.1 w).2.2
      · exact ih _ checked.2 g (List.mem_filterMap.mpr ⟨x, other, same⟩)
    · simpa [CheckedProofSlice.retained, h] using ih (pc+1) checked.2

private theorem original_grant_mem {r : Receipt} {rs : List Receipt} {c : Claim}
    (member : r ∈ rs) (w : r.witness = .assumption c) : c ∈ (grantsOf rs).map Prod.snd := by
  apply List.mem_map.mpr
  refine ⟨(r.origin.2,c), ?_, rfl⟩
  apply List.mem_filterMap.mpr
  exact ⟨payload r, List.mem_map.mpr ⟨r, member, rfl⟩, by simp [payload, grant?, w]⟩

private theorem replay_restrict (H : DeclHistory) (old small : List Claim) (rs : List Receipt)
    (keep : ∀ r ∈ rs, ∀ c, r.witness = .assumption c → c ∈ small)
    (before out : Array Claim) (run : DerivationGraph.replayFrom (ruleWitness H old) before rs = some out) :
    DerivationGraph.replayFrom (ruleWitness H small) before rs = some out := by
  induction rs generalizing before with
  | nil => exact run
  | cons r rs ih =>
    obtain ⟨mid, step, rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨ps, found, licensed, rfl⟩ := (DerivationGraph.Node.replay_eq_some_iff ..).mp step
    obtain ⟨premises, value⟩ := (RuleRequest.isInstance_eq_true_iff ..).mp licensed
    have same : r.witness.output? H small = some r.conclusion := by
      cases w : r.witness with
      | assumption c =>
        simp only [w, RuleRequest.output?] at value
        simp [RuleRequest.output?, keep r List.mem_cons_self c w]
        split at value <;> simp_all
      | _ => simpa [w, RuleRequest.output?] using value
    have first := (DerivationGraph.Node.replay_eq_some_iff (ruleWitness H small) before (before.push r.conclusion) r).mpr
      ⟨ps, found, (RuleRequest.isInstance_eq_true_iff ..).mpr ⟨premises,same⟩, rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨_, first, ih (fun row mem => keep row (List.mem_cons_of_mem _ mem)) _ rest⟩

def neededRows (src : List Receipt) (root : Nat) : Finset Nat := CheckedProofSlice.live {root} 0 src

def neededGrants (src : List Receipt) (root : Nat) : List Grant :=
  (CheckedProofSlice.retained (fun i => decide (i ∈ neededRows src root)) 0 src).filterMap grant?

def extract (H : DeclHistory) (slots : Array Claim) (cert : Certificate) : Option Certificate := do
  guard (H.wf && authorized slots cert.1)
  CheckedProofSlice.exportRoot (ruleWitness H slots.toList) cert.1 cert.2

/-- A wholly accepted, source-bound journal always exports a valid selected root. -/
theorem extracts {H : DeclHistory} {slots : Array Claim} {cert : Certificate} {c : Claim}
    (wf : H.wf = true) (auth : authorized slots cert.1 = true)
    (ok : checkCertificate H slots.toList c cert = true) : (extract H slots cert).isSome := by
  obtain ⟨cache, ran, found⟩ := (checkCertificate_eq_true_iff ..).mp ok
  simp only [extract, wf, auth, Bool.and_self, guard, ↓reduceIte, bind]
  exact (CheckedProofSlice.export_iff ..).mpr ⟨cache,c,ran,found⟩

/-- Logical support is the source's least closed row cone, projected to the
actual snapshot occurrences. The compact derivation rechecks after every
unused snapshot grant is removed. -/
theorem exact_support {H : DeclHistory} {slots : Array Claim} {src short : Certificate} {c : Claim}
    (returned : extract H slots src = some short) (ok : checkCertificate H slots.toList c src = true) :
    grantsOf short.1 = neededGrants src.1 src.2 ∧
    (∀ g ∈ grantsOf short.1, slots[g.1]? = some g.2) ∧
    checkCertificate H ((grantsOf short.1).map Prod.snd) c short = true ∧
    CheckedProofSlice.Closed (neededRows src.1 src.2) 0 src.1 ∧
    (∀ s, src.2 ∈ s → CheckedProofSlice.Closed s 0 src.1 → neededRows src.1 src.2 ⊆ s) := by
  obtain ⟨_, allowed, slice⟩ := Option.bind_eq_some_iff.mp returned
  have ⟨_, auth⟩ : H.wf = true ∧ authorized slots src.1 = true := by
    simpa [guard, Bool.and_eq_true] using congrArg Option.isSome allowed
  obtain ⟨full, compact, v, run, reduced, oldRoot, newRoot⟩ :=
    CheckedProofSlice.checked (ruleWitness H slots.toList) _ src.1 src.2 short.1 short.2 slice
  obtain ⟨_, ran, rootC⟩ := (checkCertificate_eq_true_iff ..).mp ok
  have same := Option.some.inj (run.symm.trans ran)
  subst_vars
  have rootEq := Option.some.inj (oldRoot.symm.trans rootC)
  subst v
  obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp slice
  obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp later
  obtain ⟨⟨rows,ids⟩, emitted, lastRoot⟩ := Option.bind_eq_some_iff.mp later
  obtain ⟨k,_,pair⟩ := Option.bind_eq_some_iff.mp lastRoot
  cases Option.some.inj pair
  have payloads := CheckedProofSlice.emitted_rows _ #[] 0 src.1 rows ids emitted
  have grantsEq : grantsOf rows = neededGrants src.1 src.2 :=
    congrArg (List.filterMap grant?) payloads
  have ⟨_, material⟩ : slots.size < src.1.length ∧ boundFrom slots 0 src.1 = true := by
    simpa [authorized, Bool.and_eq_true] using auth
  have authorizedRows := grants_authorized (fun i => decide (i ∈ neededRows src.1 src.2)) 0 src.1 material
  have earlier := CheckedProofSlice.earlier_replay (ruleWitness H slots.toList) src.1 #[] _ run
  have least := CheckedProofSlice.least_closed {src.2} 0 src.1 earlier
  refine ⟨grantsEq, by simpa [grantsEq, neededGrants] using authorizedRows, ?_, least.2.1, ?_⟩
  · exact (checkCertificate_eq_true_iff ..).mpr ⟨_, replay_restrict H slots.toList _ rows
      (fun r mem c w => original_grant_mem mem w) _ _ reduced, newRoot⟩
  · intro s mem closed
    exact least.2.2 s (Finset.singleton_subset_iff.mpr mem) closed

/-- Symbol IDs zero and one are the original projections. Declaration number
zero allocates symbol two. -/
def symbolRow? (n : Nat) : Option Nat := if 1 < n then some (n-2) else none

def declRow : DeclOp → DeclarationSlice.Row
  | .opaque => ⟨[],[]⟩
  | .define f x y => ⟨[],[f,x,y].filterMap symbolRow?⟩

private theorem symbol_earlier {n pc k : Nat} (bound : n ≤ pc+1) (hit : symbolRow? n = some k) :
    k < pc := by
  unfold symbolRow? at hit
  split at hit
  · cases hit; omega
  · contradiction

private theorem decl_earlier (pc : Nat) (H : DeclHistory) (wf : DeclHistory.wfFrom (pc+1) H = true) :
    ChronologicalClosure.Earlier DeclarationSlice.Row.all pc (H.map declRow) := by
  induction H generalizing pc with
  | nil => trivial
  | cons op rest ih =>
    simp only [DeclHistory.wfFrom, Bool.and_eq_true] at wf
    refine ⟨?_, ih (pc+1) wf.2⟩
    cases op with
    | «opaque» => simp [declRow, DeclarationSlice.Row.all]
    | define f x y =>
      have ⟨hf,hx,hy⟩ := of_decide_eq_true wf.1
      intro k mem
      obtain ⟨n, candidate, hit⟩ := List.mem_filterMap.mp mem
      apply symbol_earlier (n := n) (pc := pc) _ hit
      rcases (show n=f ∨ n=x ∨ n=y by simpa using candidate) with rfl | rfl | rfl <;> assumption

def declSeedsAt (frontier : Nat) (r : Receipt) : List Nat :=
  let c := r.conclusion
  let names := [c.out,c.f,c.x,c.y].filterMap (fun n => if n ≤ frontier then symbolRow? n else none)
  match r.witness with
  | .definition k => k :: names
  | _ => names

def signatureSeeds (H : DeclHistory) (rs : List Receipt) := (rs.flatMap (declSeedsAt H.frontier)).toFinset

/-- Transitive declarations of the selected proof, including any needed in its
claims only. Explicit proof origins are counted independently. -/
def signature (H : DeclHistory) (rs : List Receipt) : Finset Nat :=
  (DeclarationSlice.mark (signatureSeeds H rs) ∅ 0 (H.map declRow)).1

theorem signature_least {H : DeclHistory} (wf : H.wf = true) (rs : List Receipt) :
    signatureSeeds H rs ⊆ signature H rs ∧
    ChronologicalClosure.Closed DeclarationSlice.Row.all (signature H rs) 0 (H.map declRow) ∧
    ∀ q, signatureSeeds H rs ⊆ q → ChronologicalClosure.Closed DeclarationSlice.Row.all q 0 (H.map declRow) →
      signature H rs ⊆ q :=
  (DeclarationSlice.least (signatureSeeds H rs) ∅ (Finset.empty_subset _) 0 (H.map declRow)
    (decl_earlier 0 H wf)).1

/-- Preserve native symbol numbering. Replace each unneeded definition with
an opaque allocation, and retain every needed definition verbatim. -/
def redact (keep : Finset Nat) : Nat → DeclHistory → DeclHistory
  | _, [] => []
  | i, op :: rest => (if i ∈ keep then op else .opaque) :: redact keep (i+1) rest

private theorem redact_wf (keep : Finset Nat) (pc n : Nat) (H : DeclHistory)
    (wf : DeclHistory.wfFrom n H = true) : DeclHistory.wfFrom n (redact keep pc H) = true := by
  induction H generalizing pc n with
  | nil => rfl
  | cons op rest ih =>
    simp only [DeclHistory.wfFrom, Bool.and_eq_true] at wf
    by_cases h : pc ∈ keep
    · simp [redact, h, DeclHistory.wfFrom, wf.1, ih (pc+1) (n+1) wf.2]
    · simp [redact, h, DeclHistory.wfFrom, DeclOp.okAt, ih (pc+1) (n+1) wf.2]

private theorem redact_at (keep : Finset Nat) (pc k : Nat) (H : DeclHistory) (hit : pc+k ∈ keep) :
    (redact keep pc H)[k]? = H[k]? := by
  induction H generalizing pc k with
  | nil => rfl
  | cons op rest ih =>
    cases k with
    | zero => simpa [redact] using (show (if pc ∈ keep then some op else some DeclOp.opaque) = some op from by simp_all)
    | succ k =>
      simp only [redact, List.getElem?_cons_succ]
      exact ih (pc+1) k (by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hit)

theorem retained_definition {keep : Finset Nat} {H : DeclHistory} (wf : H.wf = true)
    {k : Nat} (hit : k ∈ keep) :
    (redact keep 0 H).definedAt? k = H.definedAt? k := by
  have hw : (redact keep 0 H).wf = true := redact_wf keep 0 1 H wf
  have same := redact_at keep 0 k H (by simpa using hit)
  simp [DeclHistory.definedAt?, wf, hw, same]

private def AgreeOn {D : Type*} (keep : Finset Nat) (a b : Assignment D) : Prop :=
  ∀ n, (n ≤ 1 ∨ n-2 ∈ keep) → a n = b n

private theorem update_agreeOn {D : Type*} {keep : Finset Nat} {a b : Assignment D}
    {old new : BinaryOperation D} (pc : Nat) (agrees : AgreeOn keep a b)
    (fresh : pc ∈ keep → old = new) :
    AgreeOn keep (update (pc+1) a old) (update (pc+1) b new) := by
  intro n retained
  by_cases isNew : n = pc+1+1
  · subst n
    rw [update_fresh, update_fresh]
    apply fresh
    rcases retained with impossible | member
    · have h : pc+1+1 ≤ 1 := impossible
      exact False.elim (by omega)
    · simpa using member
  · simpa [update, isNew] using agrees n retained

private theorem operand_retained {keep : Finset Nat} {pc f x y n : Nat}
    (closure : pc ∈ keep → ∀ i ∈ (declRow (.define f x y)).all, i ∈ keep)
    (row : pc ∈ keep) (operand : n ∈ [f,x,y]) : n ≤ 1 ∨ n-2 ∈ keep := by
  by_cases old : n ≤ 1
  · exact .inl old
  · right
    apply closure row
    exact List.mem_filterMap.mpr ⟨n, operand, by simp [symbolRow?, Nat.lt_of_not_ge old]⟩

private theorem extend_redact_agrees {D : Type*} (choices : Symbol → BinaryOperation D)
    (keep : Finset Nat) (pc : Nat) (H : DeclHistory) (a b : Assignment D)
    (agrees : AgreeOn keep a b) (closed : ChronologicalClosure.Closed DeclarationSlice.Row.all keep pc (H.map declRow)) :
    AgreeOn keep (DeclHistory.extendFrom choices (pc+1) H a)
      (DeclHistory.extendFrom choices (pc+1) (redact keep pc H) b) := by
  induction H generalizing pc a b with
  | nil => exact agrees
  | cons op rest ih =>
    obtain ⟨head, tail⟩ := closed
    cases op with
    | «opaque» =>
      simpa [redact, DeclHistory.extendFrom] using
        ih (pc+1) _ _ (update_agreeOn (old := choices (pc+1+1)) pc agrees (fun _ => rfl)) tail
    | define f x y =>
      by_cases keepRow : pc ∈ keep
      · have kept (n : Nat) (mem : n ∈ [f,x,y]) := agrees n (operand_retained head keepRow mem)
        have eq : superpose (a f) (a x) (a y) = superpose (b f) (b x) (b y) := by
          rw [kept f (by simp), kept x (by simp), kept y (by simp)]
        simpa [redact, keepRow, DeclHistory.extendFrom, ModelExtension.define] using
          ih (pc+1) _ _ (update_agreeOn pc agrees (fun _ => eq)) tail
      · simpa [redact, keepRow, DeclHistory.extendFrom, ModelExtension.define] using
          ih (pc+1) _ _ (update_agreeOn (old := superpose (a f) (a x) (a y)) (new := choices (pc+1+1))
             pc agrees (fun h => False.elim (keepRow h))) tail

/-- A retained symbol denotes precisely the same binary operation in the
original and reduced interpretations for every carrier, starting assignment,
and choice of opaque operations. -/
theorem interpretation_preserved {D : Type*} (choices : Symbol → BinaryOperation D) (a : Assignment D)
    {H : DeclHistory} (wf : H.wf = true) (rs : List Receipt) (n : Nat)
    (kept : n ≤ 1 ∨ n-2 ∈ signature H rs) :
    H.extend choices a n = (redact (signature H rs) 0 H).extend choices a n :=
  extend_redact_agrees choices (signature H rs) 0 H a a (fun _ _ => rfl)
    (signature_least wf rs).2.1 n kept

private theorem replay_redact {H : DeclHistory} (wf : H.wf = true) (keep : Finset Nat) (grants : List Claim)
    (rs : List Receipt) (required : ∀ r ∈ rs, ∀ k, r.witness = .definition k → k ∈ keep)
    (before out : Array Claim) (run : DerivationGraph.replayFrom (ruleWitness H grants) before rs = some out) :
    DerivationGraph.replayFrom (ruleWitness (redact keep 0 H) grants) before rs = some out := by
  induction rs generalizing before with
  | nil => exact run
  | cons r rs ih =>
    obtain ⟨mid, step, rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨ps, found, licensed, rfl⟩ := (DerivationGraph.Node.replay_eq_some_iff ..).mp step
    obtain ⟨premises, value⟩ := (RuleRequest.isInstance_eq_true_iff ..).mp licensed
    have same : r.witness.output? (redact keep 0 H) grants = some r.conclusion := by
      cases w : r.witness with
      | definition k => simpa [RuleRequest.output?, retained_definition wf (required r List.mem_cons_self k w)] using
          (show H.definedAt? k = some r.conclusion by simpa [w, RuleRequest.output?] using value)
      | _ => simpa [w, RuleRequest.output?] using value
    have first := (DerivationGraph.Node.replay_eq_some_iff (ruleWitness (redact keep 0 H) grants) before (before.push r.conclusion) r).mpr
      ⟨ps, found, (RuleRequest.isInstance_eq_true_iff ..).mpr ⟨premises,same⟩, rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨_,first,ih (fun row mem => required row (List.mem_cons_of_mem _ mem)) _ rest⟩

theorem reduced_theory_checks {H : DeclHistory} {slots : Array Claim} {src short : Certificate} {c : Claim}
    (returned : extract H slots src = some short) (ok : checkCertificate H slots.toList c src = true) :
    checkCertificate (redact (signature H short.1) 0 H) ((grantsOf short.1).map Prod.snd) c short = true := by
  obtain ⟨_, allowed, _⟩ := Option.bind_eq_some_iff.mp returned
  have ⟨wf, _⟩ : H.wf = true ∧ authorized slots src.1 = true := by simpa [guard, Bool.and_eq_true] using congrArg Option.isSome allowed
  obtain ⟨cache, ran, found⟩ := (checkCertificate_eq_true_iff ..).mp (exact_support returned ok).2.2.1
  apply (checkCertificate_eq_true_iff ..).mpr
  refine ⟨cache, replay_redact wf _ _ short.1 ?_ _ _ ran, found⟩
  intro r mem k defn
  apply (signature_least wf short.1).1
  simp only [signatureSeeds, List.mem_toFinset, List.mem_flatMap]
  exact ⟨r, mem, by simp [declSeedsAt, defn]⟩

theorem reduced_derives {H : DeclHistory} {slots : Array Claim} {src short : Certificate} {c : Claim}
    (returned : extract H slots src = some short) (ok : checkCertificate H slots.toList c src = true) :
    Derives (Rule (redact (signature H short.1) 0 H) ((grantsOf short.1).map Prod.snd)) c := by
  obtain ⟨_, ran, found⟩ := (checkCertificate_eq_true_iff ..).mp (reduced_theory_checks returned ok)
  exact DerivationGraph.root_sound _ ran found

private theorem grant_or_primitive {H : DeclHistory} {ax ps : List Claim} {c : Claim}
    (licensed : Rule H ax ps c) : c ∈ ax ∨ Rule H [] ps c := by
  obtain ⟨req, ok⟩ := licensed
  obtain ⟨parents, produced⟩ := (RuleRequest.isInstance_eq_true_iff ..).mp ok
  cases req with
  | assumption a =>
    left
    by_cases h : a ∈ ax
    · have eq : a = c := by simpa [RuleRequest.output?, h] using produced
      simpa [← eq] using h
    · simp [RuleRequest.output?, h] at produced
  | _ =>
    right
    exact ⟨_, (RuleRequest.isInstance_eq_true_iff ..).mpr ⟨parents, produced⟩⟩

/-- Uniform equational validity depends only on these source grants in the
model of the reduced declaration history. Other opaque interpretations remain arbitrary. -/
theorem reduced_forces {D : Type*} (choices : Symbol → BinaryOperation D) {base : Assignment D}
    (proj : Projects base) {H : DeclHistory} {slots : Array Claim} {src short : Certificate} {c : Claim}
    (returned : extract H slots src = some short) (ok : checkCertificate H slots.toList c src = true)
    (assumptions : ∀ g ∈ grantsOf short.1,
      Forces (redact (signature H short.1) 0 H).frontier
        ((redact (signature H short.1) 0 H).extend choices base) g.2) :
    Forces (redact (signature H short.1) 0 H).frontier
      ((redact (signature H short.1) 0 H).extend choices base) c := by
  apply Derives.least _ _ (reduced_derives returned ok)
  intro ps result step children
  rcases grant_or_primitive step with supplied | primitive
  · obtain ⟨g, mem, rfl⟩ := List.mem_map.mp supplied
    exact assumptions g mem
  · exact rule_forces choices proj primitive children

namespace IndexedSlice

/-- The same backwards pass can use a hash table for physical row addresses. -/
def mark {α : Type} (parents : α → List Nat) (seed : Std.HashSet Nat) (pc : Nat) :
    List α → Std.HashSet Nat
  | [] => seed
  | r :: rs =>
    let used := mark parents seed (pc+1) rs
    if pc ∈ used then used.insertMany (parents r) else used

theorem mem_mark {α : Type} (parents : α → List Nat) (seed : Std.HashSet Nat)
    (seeds : Finset Nat) (init : ∀ i, i ∈ seed ↔ i ∈ seeds) (pc : Nat) (rs : List α) (k : Nat) :
    k ∈ mark parents seed pc rs ↔ k ∈ ChronologicalClosure.live parents seeds pc rs := by
  induction rs generalizing pc k with
  | nil => exact init k
  | cons r rs ih =>
    simp only [mark, ChronologicalClosure.live]
    by_cases keep : pc ∈ mark parents seed (pc+1) rs
    · simp [keep, (ih (pc+1) pc).mp keep, ih (pc+1) k]
    · have skipped : pc ∉ ChronologicalClosure.live parents seeds (pc+1) rs := fun h => keep ((ih (pc+1) pc).mpr h)
      simpa only [ite_eq_right keep, ite_eq_right skipped] using ih (pc+1) k

def rowMask (src : List Receipt) (root : Nat) : Std.HashSet Nat :=
  mark (·.parents) (Std.HashSet.ofList [root]) 0 src

theorem row_mem (src : List Receipt) (root i : Nat) : i ∈ rowMask src root ↔ i ∈ neededRows src root :=
  mem_mark (fun r : Receipt => r.parents) (Std.HashSet.ofList [root]) {root} (by intro k; simp; exact eq_comm) 0 src i

/-- Keep the computed table outside the per-row callback. The certificate
receiver can validate its full source once, then compact that exact history. -/
def remap (kept : Std.HashSet Nat) (cert : Certificate) : Option Certificate := do
  let (rows, ids) ← CheckedProofSlice.emit (fun i => decide (i ∈ kept)) #[] 0 cert.1
  let k ← ids[cert.2]?.join
  return (rows, k)

def compact (cert : Certificate) : Option Certificate := remap (rowMask cert.1 cert.2) cert

theorem compact_eq_export {H : DeclHistory} {slots : Array Claim} {cert : Certificate} {c : Claim}
    (checked : checkCertificate H slots.toList c cert = true) :
    compact cert = CheckedProofSlice.exportRoot (ruleWitness H slots.toList) cert.1 cert.2 := by
  obtain ⟨cache, ran, found⟩ := (checkCertificate_eq_true_iff ..).mp checked
  change DerivationGraph.replayFrom (ruleWitness H slots.toList) #[] cert.1 = some cache at ran
  unfold compact remap CheckedProofSlice.exportRoot CheckedProofSlice.slice
  have eq : (fun i => decide (i ∈ rowMask cert.1 cert.2)) =
      (fun i => decide (i ∈ CheckedProofSlice.live {cert.2} 0 cert.1)) := by
    funext i; simp only [row_mem, neededRows]
  rw [eq, ran]; simp [found]; rfl

def signatureMask (H : DeclHistory) (rs : List Receipt) : Std.HashSet Nat :=
  mark DeclarationSlice.Row.all (Std.HashSet.ofList (rs.flatMap (declSeedsAt H.frontier))) 0 (H.map declRow)

theorem signature_mem (H : DeclHistory) (rs : List Receipt) (i : Nat) :
    i ∈ signatureMask H rs ↔ i ∈ signature H rs := by
  have bound := (DeclarationSlice.mark_spec (signatureSeeds H rs) ∅ (Finset.empty_subset _) 0 (H.map declRow)).1
  unfold signature
  rw [bound]
  exact mem_mark DeclarationSlice.Row.all _ _ (by simp [signatureSeeds]) _ _ i

def redactMask (kept : Std.HashSet Nat) : Nat → DeclHistory → DeclHistory
  | _, [] => []
  | i, op :: rest => (if i ∈ kept then op else .opaque) :: redactMask kept (i+1) rest

theorem redactMask_signature (H : DeclHistory) (rs : List Receipt) (pc : Nat) (ds : DeclHistory) :
    redactMask (signatureMask H rs) pc ds = redact (signature H rs) pc ds := by
  induction ds generalizing pc with
  | nil => rfl
  | cons op ds ih => simp [redactMask, redact, signature_mem, ih]

/-- Opaque rows contribute no outgoing declaration edges. Traverse only the
material suffix, using absolute declaration addresses throughout. The result
also contains the finitely many prefix addresses reached by an actual edge. -/
def signatureMaskSuffix (base : Nat) (defs : Array DeclOp) (rs : List Receipt) : Std.HashSet Nat :=
  mark DeclarationSlice.Row.all (Std.HashSet.ofList (rs.flatMap (declSeedsAt (base+defs.size+1))))
    base (defs.toList.map declRow)

theorem signatureMaskSuffix_mem (base : Nat) (defs : Array DeclOp) (rs : List Receipt) (i : Nat) :
    i ∈ signatureMaskSuffix base defs rs ↔
      i ∈ ChronologicalClosure.live DeclarationSlice.Row.all
        (rs.flatMap (declSeedsAt (base+defs.size+1))).toFinset base (defs.toList.map declRow) :=
  mem_mark DeclarationSlice.Row.all _ _ (by simp) _ _ i

private theorem mark_opaque_prefix (seed : Std.HashSet Nat) (pc n : Nat) (rows : List DeclarationSlice.Row) :
    mark DeclarationSlice.Row.all seed pc (List.replicate n (declRow .opaque) ++ rows) =
      mark DeclarationSlice.Row.all seed (pc+n) rows := by
  induction n generalizing pc with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, mark, ih]
    have offset : pc+1+n = pc+(n+1) := by omega
    simp [declRow, DeclarationSlice.Row.all, offset]

theorem signatureMaskSuffix_eq (base : Nat) (defs : Array DeclOp) (rs : List Receipt) :
    signatureMaskSuffix base defs rs = signatureMask (Indexed.expanded base defs) rs := by
  simp [signatureMaskSuffix, signatureMask, Indexed.expanded, DeclHistory.frontier, mark_opaque_prefix]

/-- Redact material suffix entries in place in the numbering scheme. The
implicit opaque prefix consumes no cells in the returned vector. -/
def redactSuffix (base : Nat) (defs : Array DeclOp) (kept : Std.HashSet Nat) : Array DeclOp :=
  (redactMask kept base defs.toList).toArray

private theorem redact_opaque_prefix (mask : Std.HashSet Nat) (pc n : Nat) (rest : DeclHistory) :
    redactMask mask pc (List.replicate n .opaque ++ rest) =
      List.replicate n .opaque ++ redactMask mask (pc+n) rest := by
  induction n generalizing pc with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ, redactMask, ih, Nat.add_left_comm, Nat.add_comm]

theorem expand_redactSuffix (base : Nat) (defs : Array DeclOp) (rs : List Receipt) :
    Indexed.expanded base (redactSuffix base defs (signatureMaskSuffix base defs rs)) =
      redact (signature (Indexed.expanded base defs) rs) 0 (Indexed.expanded base defs) := by
  rw [← redactMask_signature (Indexed.expanded base defs) rs 0 (Indexed.expanded base defs),
    signatureMaskSuffix_eq]
  generalize signatureMask (Indexed.expanded base defs) rs = mask
  simp [Indexed.expanded, redactSuffix, redact_opaque_prefix]

private theorem opaque_wf (n a : Nat) : DeclHistory.wfFrom a (List.replicate n .opaque) = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, DeclHistory.wfFrom, DeclOp.okAt, ih]

theorem wf_sparse (base : Nat) (defs : Array DeclOp) :
    (Indexed.expanded base defs).wf = DeclHistory.wfFrom (base+1) defs.toList := by
  simp [Indexed.expanded, DeclHistory.wf, DeclHistory.wfFrom_append, opaque_wf]

/-- Authorize the native snapshot and replay the whole source before emitting
the selected receipt cone. The physical mask is built once. -/
def receive (base : Nat) (defs : Array DeclOp) (slots : Array Claim) (src : Certificate)
    (claim : Claim) : Option Certificate :=
  if authorized slots src.1 && Indexed.check base defs slots.toList .dag claim src then
    compact src
  else none

theorem receive_sound {base : Nat} {defs : Array DeclOp} {slots : Array Claim} {src short : Certificate} {c : Claim}
    (ok : receive base defs slots src c = some short) :
    extract (Indexed.expanded base defs) slots src = some short ∧
    checkCertificate (Indexed.expanded base defs) slots.toList c src = true := by
  unfold receive at ok
  split at ok
  · rename_i h
    obtain ⟨auth, ran⟩ := (show _ ∧ _ by simpa only [Bool.and_eq_true] using h)
    obtain ⟨dwf, decoded⟩ := (Indexed.check_iff_decode ..).mp ran
    have wf : (Indexed.expanded base defs).wf = true := (wf_sparse base defs).trans dwf
    rw [Exchange.decode_encode] at decoded
    have checked := certify_checked _ _ decoded
    refine ⟨?_,checked⟩
    rw [compact_eq_export checked] at ok
    simpa [extract, wf, auth] using ok
  · contradiction

theorem receive_iff {base : Nat} {defs : Array DeclOp} {slots : Array Claim} {src short : Certificate} {c : Claim} :
    receive base defs slots src c = some short ↔
      extract (Indexed.expanded base defs) slots src = some short ∧
        checkCertificate (Indexed.expanded base defs) slots.toList c src = true := by
  refine ⟨receive_sound, ?_⟩
  rintro ⟨issued, checked⟩
  obtain ⟨_, allowed, slice⟩ := Option.bind_eq_some_iff.mp issued
  have ⟨wf, auth⟩ : (Indexed.expanded base defs).wf = true ∧ authorized slots src.1 = true := by
    simpa [guard, Bool.and_eq_true] using congrArg Option.isSome allowed
  have dsWf : DeclHistory.wfFrom (base+1) defs.toList = true := (wf_sparse base defs).symm.trans wf
  have indexed := (Indexed.check_iff_decode base defs slots.toList .dag c src).mpr
    ⟨dsWf, by simp [Exchange.decode_encode, certify?, checked]⟩
  simp [receive, auth, indexed, compact_eq_export checked, slice]; rfl

/-- End-to-end statement for the indexed corpus receiver. The reduced
signature and exact retained grants license the root in every presentation. -/
theorem receiver_rechecks {base : Nat} {defs : Array DeclOp} {slots : Array Claim} {src short : Certificate} {c : Claim}
    (b : Backend) (ok : receive base defs slots src c = some short) :
    let H := Indexed.expanded base defs
    let reduced := redactMask (signatureMask H short.1) 0 H
    Indexed.check 0 reduced.toArray ((grantsOf short.1).map Prod.snd) b c short = true := by
  obtain ⟨exported, valid⟩ := receive_sound ok
  let H := Indexed.expanded base defs
  obtain ⟨_, accepted, _⟩ := Option.bind_eq_some_iff.mp exported
  have ⟨wf, _⟩ : H.wf = true ∧ authorized slots src.1 = true := by
    simpa [guard, Bool.and_eq_true, H] using congrArg Option.isSome accepted
  let ds := redact (signature H short.1) 0 H
  have dsWf : ds.wf = true := redact_wf _ 0 1 H wf
  have checked : checkCertificate ds ((grantsOf short.1).map Prod.snd) c short = true := reduced_theory_checks exported valid
  dsimp only
  rw [redactMask_signature]
  change Indexed.check 0 ds.toArray _ b c short = true
  apply (Indexed.check_iff_decode ..).mpr
  exact ⟨by simpa [DeclHistory.wf] using dsWf,
    by simp [Indexed.expanded, Exchange.decode_encode, certify?, checked]⟩

/-- The executable reduced check keeps the snapshot frontier in one natural
number and allocates only material declarations, even at a maximal native ID. -/
theorem receiver_rechecks_suffix {base : Nat} {defs : Array DeclOp} {slots : Array Claim}
    {src short : Certificate} {c : Claim} (b : Backend) (ok : receive base defs slots src c = some short) :
    let reduced := redactSuffix base defs (signatureMaskSuffix base defs short.1)
    Indexed.check base reduced ((grantsOf short.1).map Prod.snd) b c short = true := by
  obtain ⟨issued, valid⟩ := receive_sound ok
  let H := Indexed.expanded base defs
  let mask := signature H short.1
  let ds := redactSuffix base defs (signatureMaskSuffix base defs short.1)
  have same : Indexed.expanded base ds = redact mask 0 H := expand_redactSuffix base defs short.1
  obtain ⟨_, guardOK, _⟩ := Option.bind_eq_some_iff.mp issued
  have ⟨wf, _⟩ : H.wf = true ∧ authorized slots src.1 = true := by
    simpa [guard, Bool.and_eq_true, H] using congrArg Option.isSome guardOK
  have dwf : (redact mask 0 H).wf = true := redact_wf _ 0 1 H wf
  have verdict := reduced_theory_checks issued valid
  apply (Indexed.check_iff_decode base ds _ b c short).mpr
  refine ⟨by rw [← wf_sparse, same]; exact dwf, ?_⟩
  rw [same, Exchange.decode_encode]
  exact (ite_eq_left verdict : (if checkCertificate (redact mask 0 H) _ c short then some short else none) = some short)

end IndexedSlice

namespace Controls

def zero := projectionFirst 0 0
def init : Receipt := ⟨zero, .proj1 0 0, [], ("micromath.init",0)⟩
def seed (i : Nat) : Receipt := ⟨zero, .assumption zero, [], ("micromath.snapshot",i)⟩
def sub (ids : List Nat) : Receipt := ⟨zero, .sub1 zero zero zero zero, ids, ("micromath.step",0)⟩
def source (ids : List Nat) : Certificate := ([init, seed 0, seed 1, sub ids], 3)

/-- Two authorized slots have equal equations. Repeated use of the second
slot only retains that slot. Using both retains both original slot numbers. -/
theorem duplicate_grants :
    (extract [] #[zero,zero] (source [2,2,2,2])).map (fun c => (grantsOf c.1, c.1.map (·.parents))) =
      some ([(1,zero)],[[],[0,0,0,0]]) ∧
    (extract [] #[zero,zero] (source [2,1,1,2])).map (fun c => (grantsOf c.1, c.1.map (·.parents))) =
      some ([(0,zero),(1,zero)],[[],[],[1,0,0,1]]) := by decide +kernel

/-- Relabeling the second slot as the first preserves membership of the
equation in the snapshot but violates physical source authority. -/
theorem forged_slot_refused :
    let counterfeit : Certificate := ([init, seed 0, seed 0, sub [2,2,2,2]], 3)
    checkCertificate [] [zero,zero] zero counterfeit = true ∧
      (extract [] #[zero,zero] counterfeit).isNone = true := by decide +kernel

/-- Reflexivity at symbol three does not cite its definition theorem. Its
signature still requires the definition and the opaque symbol on which it depends. -/
theorem implicit_signature :
    let H : DeclHistory := [.opaque, .define 2 0 1, .define 0 1 1]
    let rs : List Receipt := [⟨reflexivity 3,.refl 3,[],("micromath.step",2)⟩]
    signature H rs = {0,1} ∧ grantsOf rs = [] ∧
      redact (signature H rs) 0 H = [.opaque,.define 2 0 1,.opaque] ∧
      checkCertificate (redact (signature H rs) 0 H) [] (reflexivity 3) (rs,0) = true := by
  decide +kernel


/-- Two fresh definitions end at UINT64_MAX; the earlier definition is used
through its symbol in the second. No proof cites the earlier definition as a
theorem. The sparse mask nevertheless requires both declaration positions. -/
theorem maximal_definition_frontier :
    let base := 2^64 - 4
    let defs : Array DeclOp := #[.define 2 0 1, .define (base+2) 1 0]
    let c := definition (base+2) (base+2) 1 0
    let rs : List Receipt := [init, ⟨c,.definition (base+1),[],("micromath.define",1)⟩]
    let cert := (rs,1)
    let mask := IndexedSlice.signatureMaskSuffix base defs rs
    (IndexedSlice.receive base defs #[] cert c).isSome = true ∧
      base ∈ mask ∧ base+1 ∈ mask ∧ 0 ∈ mask ∧ 1 ∉ mask ∧
      IndexedSlice.redactSuffix base defs mask = defs ∧
      Indexed.check base #[.define 2 0 1, .opaque] [] .dag c cert = false := by
  dsimp only
  simp only [IndexedSlice.receive, IndexedSlice.compact, IndexedSlice.remap,
    IndexedSlice.row_mem, IndexedSlice.redactSuffix, IndexedSlice.redactMask, IndexedSlice.signatureMaskSuffix_mem]
  decide +kernel

/-- A maximal snapshot with an empty suffix can still issue a projection. -/
theorem maximal_opaque_frontier :
    let base := 2^64-2
    let x := 2^64-1
    let c := projectionFirst x x
    let cert : Certificate := ([init,⟨c,.proj1 x x,[],("micromath.step",0)⟩],1)
    (IndexedSlice.receive base #[] #[] cert c).isSome = true ∧
      IndexedSlice.redactSuffix base #[] (IndexedSlice.signatureMaskSuffix base #[] cert.1) = #[] := by
  dsimp only
  simp only [IndexedSlice.receive, IndexedSlice.compact, IndexedSlice.remap,
    IndexedSlice.row_mem, IndexedSlice.redactSuffix, IndexedSlice.redactMask]
  decide +kernel

end Controls

end Mettapedia.Logic.TierZero.Adequacy.MicromathTransport.GrantSlice
