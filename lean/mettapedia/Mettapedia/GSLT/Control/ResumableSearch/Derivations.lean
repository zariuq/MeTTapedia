module

public import Mettapedia.GSLT.Control.ResumableSearch.Cursor
public import Mettapedia.GSLT.Compilation.Correctness.ContextualEnumeration
public import Mettapedia.Logic.RuleMulticategoryGraphs

/-!
# All proofs of a judgment, read from shared derivation graphs

A proof of a judgment of a contextual presentation is a certificate tree: each node names a
position of the supply, whose rule instance fixes a site and an assignment, and cites its
premises in order. Two positions decoding to one instance give two trees here; `Instances` names
the instance itself, so that each proof is published once. A finite description of a proof is a derivation graph, which may share a subproof among
several citations. The existing reader replays the graph, and unfolding it gives the closed
derivation it presents (`Logic.RuleMulticategoryGraphs`).

- `proofs`: the presentation of the proofs of a judgment by graph descriptions. Every offered
  proof is accepted by the reader (`proofs_holds`); every accepted tree is the unfolding of a
  description (`expand_indices` with `RuleWitness.presented`).
- Two descriptions that unfold to one tree are one proof: a shared and an unshared description
  are published once. Two trees with one conclusion are two proofs, including the same instances
  cited in another order (`Examples.four_proofs`).
- A guide may propose descriptions; a complete enumeration of all descriptions runs beside it
  (`Examples.guided`).
- Exhaustion needs a certificate from outside the run. In the example, the classification of
  every proof (`Examples.word_classify`) certifies that one round has published them all, while
  the empty start is a bounded miss (`Examples.miss_then_exhausted`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.ResumableSearch.Derivations

open Mettapedia.Logic
open Mettapedia.Logic.DerivationGraph
open Mettapedia.Logic.RuleSignature Mettapedia.Logic.CartesianMulticategory

/-! ## Certificate trees as data -/

variable {J W : Type}

/-- Decide equality of certificate trees by their conclusions, witnesses and ordered children. -/
def decideEqual [DecidableEq J] [DecidableEq W] : (d e : Derivation J W) → Decidable (d = e)
  | .node c w n children, .node c' w' n' children' =>
    if same : c = c' ∧ w = w' ∧ n = n' then by
      obtain ⟨rfl, rfl, rfl⟩ := same
      have each : ∀ i, Decidable (children i = children' i) := fun i => decideEqual (children i) (children' i)
      exact decidable_of_iff (∀ i, children i = children' i)
        ⟨fun pointwise => by rw [funext pointwise],
          fun equal i => by rw [eq_of_heq (Derivation.node.inj equal).2.2.2]⟩
    else isFalse (by
      intro equal
      cases equal
      exact same ⟨rfl, rfl, rfl⟩)

instance [DecidableEq J] [DecidableEq W] : DecidableEq (Derivation J W) := decideEqual

/-! ## Reading descriptions -/

section Reading

open Mettapedia.OSLF.Binding (Signature Ctx)
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Correctness
open PresentationSearch (Supply Choice Code)

variable {S : Signature} {Head : Type} {arity : Head → List (Ctx S × S.Srt)}
  {G : Mettapedia.GSLT.Compilation.Correctness.Presentation arity} {B : Frame S}
  [DecidableEq (Judgment arity B)] (read : Supply G B)

/-- A proof: a certificate tree whose witnesses are positions of the supply. -/
abbrev Proof (arity : Head → List (Ctx S × S.Srt)) (B : Frame S) := Derivation (Judgment arity B) Nat

/-- A proof of a judgment: accepted by the reader, with this conclusion. -/
def Proves (j : Judgment arity B) (d : Proof arity B) : Prop :=
  d.valid (PresentationSearch.rules read) = true ∧ d.concl = j

/-- **The proof a description presents.** The graph is expanded with the supply and replayed by
the unfolding reader; the root is the cited position. -/
def unfold (code : Code) : Option (Proof arity B) :=
  (PresentationSearch.expand read code.2).bind fun nodes =>
    (replayWith (RuleWitness.termStep (PresentationSearch.rules read))
      (#[] : Array (Σ b, Term (PresentationSearch.rules read).signature closedContext b)) nodes).bind
        fun terms => (terms[code.1]?).map fun entry =>
          RuleWitness.toDerivation (PresentationSearch.rules read) entry.2

theorem unfold_eq_some {code : Code} {d : Proof arity B} :
    unfold read code = some d ↔
      ∃ nodes terms entry, PresentationSearch.expand read code.2 = some nodes ∧
        replayWith (RuleWitness.termStep (PresentationSearch.rules read))
          (#[] : Array (Σ b, Term (PresentationSearch.rules read).signature closedContext b)) nodes = some terms ∧
        terms[code.1]? = some entry ∧ RuleWitness.toDerivation (PresentationSearch.rules read) entry.2 = d := by
  constructor
  · intro unfolded
    rw [unfold] at unfolded
    obtain ⟨nodes, expanded, rest⟩ := Option.bind_eq_some_iff.mp unfolded
    obtain ⟨terms, replayed, last⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨entry, found, rfl⟩ := Option.map_eq_some_iff.mp last
    exact ⟨nodes, terms, entry, expanded, replayed, found, rfl⟩
  · rintro ⟨nodes, terms, entry, expanded, replayed, found, rfl⟩
    rw [unfold, expanded, Option.bind_some, replayed, Option.bind_some, found]
    rfl

/-- The unfolding step reads only the conclusion and the witness of a node. -/
theorem termStep_congr {O O' : Type} {n : Nat} {Γ : Fin n → Judgment arity B}
    (a : Node (Judgment arity B) Nat O) (b : Node (Judgment arity B) Nat O')
    (conclusion : a.conclusion = b.conclusion) (witness : a.witness = b.witness)
    (premises : List (Σ c, Term (PresentationSearch.rules read).signature Γ c)) :
    RuleWitness.termStep (PresentationSearch.rules read) a premises =
      RuleWitness.termStep (PresentationSearch.rules read) b premises := by
  obtain ⟨c, w, ps, o⟩ := a
  obtain ⟨c', w', ps', o'⟩ := b
  simp only at conclusion witness
  subst conclusion witness
  rfl

/-- **Every replayed graph has a description by instance positions.** Expanding the positions
with the supply replays to exactly the same closed derivations. -/
theorem expand_indices {O : Type} {n : Nat} {Γ : Fin n → Judgment arity B} :
    ∀ (nodes : List (Node (Judgment arity B) Nat O))
      (cache terms : Array (Σ c, Term (PresentationSearch.rules read).signature Γ c)),
      replayWith (RuleWitness.termStep (PresentationSearch.rules read)) cache nodes = some terms →
        ∃ nodes', PresentationSearch.expand read (nodes.map fun node => (node.witness, node.parents)) = some nodes' ∧
          replayWith (RuleWitness.termStep (PresentationSearch.rules read)) cache nodes' = some terms
  | [], cache, terms, ok => ⟨[], rfl, ok⟩
  | node :: rest, cache, terms, ok => by
      simp only [replayWith] at ok
      cases found : lookupPremises cache node.parents with
      | none => simp [found] at ok
      | some premises =>
          rw [found] at ok
          cases stepped : RuleWitness.termStep (PresentationSearch.rules read) node premises with
          | none => simp [stepped] at ok
          | some value =>
              simp only [stepped] at ok
              have accepted : (PresentationSearch.rules read).isInstance node.witness
                  (premises.map Sigma.fst) node.conclusion = true := by
                unfold RuleWitness.termStep at stepped
                split at stepped
                · assumption
                · cases stepped
              cases given : read node.witness with
              | none =>
                  simp [PresentationSearch.rules, OfferedDerivations.rules, given] at accepted
              | some r =>
                  have same : r.conclusion = node.conclusion := by
                    simp [PresentationSearch.rules, OfferedDerivations.rules, given] at accepted
                    exact accepted.2
                  obtain ⟨tail, expanded, replayed⟩ := expand_indices rest (cache.push value) terms ok
                  let rebuilt : Node (Judgment arity B) Nat Nat :=
                    ⟨r.conclusion, node.witness, node.parents, node.witness⟩
                  refine ⟨rebuilt :: tail, ?_, ?_⟩
                  · simp only [PresentationSearch.expand, OfferedDerivations.expand, List.map_cons, given]
                    simp only [PresentationSearch.expand] at expanded
                    rw [expanded]
                    rfl
                  · have step' : RuleWitness.termStep (PresentationSearch.rules read) (Γ := Γ) rebuilt premises =
                        some value :=
                      (termStep_congr read rebuilt node same rfl premises).trans stepped
                    have found' : lookupPremises cache rebuilt.parents = some premises := found
                    simp only [replayWith, found', step']
                    exact replayed

/-- **The proofs of a judgment**, described by derivation graphs. The work is not consulted: a
description is read at once. -/
def proofs (j : Judgment arity B) : Presentation Code (Proof arity B) (Proves read j) where
  offer code _ := (unfold read code).toList.filter fun d => decide (d.concl = j)
  sound := by
    intro code _ d member
    obtain ⟨inside, last⟩ := List.mem_filter.mp member
    obtain ⟨nodes, terms, entry, _, _, _, rfl⟩ := (unfold_eq_some read).mp (by simpa using inside)
    exact ⟨RuleWitness.toDerivation_valid entry.2, of_decide_eq_true last⟩
  complete := by
    rintro d ⟨valid, rfl⟩
    obtain ⟨nodes, terms, replayed, last⟩ := RuleWitness.presented (PresentationSearch.rules read)
      (RuleWitness.ofDerivation (PresentationSearch.rules read) (Γ := closedContext) d valid)
    obtain ⟨nodes', expanded, again⟩ := expand_indices read nodes #[] terms replayed
    refine ⟨(terms.size - 1, nodes.map fun node => (node.witness, node.parents)), 0, ?_⟩
    have root : terms[terms.size - 1]? =
        some ⟨d.concl, RuleWitness.ofDerivation (PresentationSearch.rules read) (Γ := closedContext) d valid⟩ := by
      rw [← Array.back?_eq_getElem?]
      exact last
    have read_ : unfold read (terms.size - 1, nodes.map fun node => (node.witness, node.parents)) = some d :=
      (unfold_eq_some read).mpr ⟨nodes', terms, _, expanded, again, root,
        RuleWitness.toDerivation_ofDerivation (interface := PresentationSearch.rules read)
          (Γ := closedContext) d valid⟩
    simp [read_]

/-- **Every published proof is a proof of the presentation.** -/
theorem proves_holds {j : Judgment arity B} {d : Proof arity B} (proves : Proves read j d) : G.Holds j := by
  obtain ⟨valid, rfl⟩ := proves
  exact PresentationSearch.derives read (Derivation.valid_sound (PresentationSearch.rules read) d valid)

/-- With a supply covering every rule instance, every judgment the presentation derives has a
proof, hence one that the cursor publishes. -/
theorem exists_proof (all : PresentationSearch.Covers read) {j : Judgment arity B} (holds : G.Holds j) :
    ∃ d, Proves read j d := by
  obtain ⟨d, valid, concl⟩ := Derives.exists_derivation (PresentationSearch.rules read)
    ((PresentationSearch.adequate read all j).mpr holds)
  exact ⟨d, valid, concl⟩

end Reading

/-! ## Four proofs of one judgment -/

namespace Examples

open Mettapedia.OSLF.Binding (Signature Ctx)
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Hosting.Premises (ContextualInference)
open PresentationSearch (Supply Choice Code)
open PresentationSearch.Examples (nodes frame point name Point)

inductive Kind where | letter | word deriving DecidableEq

abbrev kinds : Kind → List (Ctx nodes × nodes.Srt) := fun _ => [([], ())]

def unary {n : Nat} (k : Kind) (a : point n) : Judgment kinds (frame n) := ⟨k, [], .cons a .nil⟩

/-- Two rules give the same letter; a third cites one letter twice. -/
inductive Site where | first | second | twice

def rule : Site → ContextualInference (S := nodes) kinds
  | .first => ⟨frame 0, [], unary .letter (name .a)⟩
  | .second => ⟨frame 0, [], unary .letter (name .a)⟩
  | .twice =>
    let x : Fin 1 → point 1 := generator (frame 1).arity
    ContextualInference.mk (frame 1) [unary .letter (x 0), unary .letter (x 0)] (unary .word (x 0))

def language : Mettapedia.GSLT.Compilation.Correctness.Presentation (S := nodes) kinds := ⟨Site, rule⟩

def supply : Supply language (frame 0)
  | 0 => some ⟨.first, fun i => Fin.elim0 i⟩
  | 1 => some ⟨.second, fun i => Fin.elim0 i⟩
  | 2 => some ⟨.twice, fun _ => name (n := 0) .a⟩
  | _ => none

local instance : DecidableEq (Judgment kinds (frame 0)) := PresentationSearch.judgmentEq kinds (frame 0)

def goal : Judgment kinds (frame 0) := unary .word (name .a)

/-- One proof of the letter, cited twice through one shared node. -/
def sharedFirst : Code := (1, [(0, []), (2, [0, 0])])
/-- The same proof with the letter proved twice. -/
def plainFirst : Code := (2, [(0, []), (0, []), (2, [0, 1])])
def firstSecond : Code := (2, [(0, []), (1, []), (2, [0, 1])])
def secondFirst : Code := (2, [(0, []), (1, []), (2, [1, 0])])
def sharedSecond : Code := (1, [(1, []), (2, [0, 0])])
/-- A citation of a later node is refused. -/
def forward : Code := (1, [(2, [1, 1]), (0, [])])
/-- A proof of the letter is no proof of the word. -/
def letterOnly : Code := (0, [(0, [])])

def proposals : List Code := [sharedFirst, plainFirst, firstSecond, secondFirst, sharedSecond, forward, letterOnly]

def codes (k : Nat) : Option Code := Encodable.decode k

theorem codes_onto (c : Code) : ∃ k, codes k = some c := ⟨Encodable.encode c, Encodable.encodek c⟩

/-- A guide proposes descriptions in the first round; dovetailing over every description runs
beside it. -/
def guided : Schedule Code := fun r =>
  (if r = 0 then proposals.map fun c => (c, 0) else []) ++ Schedule.diagonal codes r

theorem guided_covers : guided.Covers := by
  intro c n
  obtain ⟨r, member⟩ := Schedule.diagonal_covers codes_onto c n
  exact ⟨r, List.mem_append_right _ member⟩

/-- **One proof, two descriptions; four proofs, one conclusion.** The shared and the unshared
description present one proof. Citing the two letter rules in either order gives two proofs.
A forward citation is refused. -/
theorem descriptions :
    unfold supply sharedFirst = unfold supply plainFirst ∧
    unfold supply firstSecond ≠ unfold supply secondFirst ∧
    unfold supply sharedFirst ≠ unfold supply sharedSecond ∧
    unfold supply forward = none := by
  decide +kernel

/-- **All four proofs are published in the first round, each once.** -/
theorem four_proofs :
    let c : Cursor (batchOf (proofs supply goal) guided) := Cursor.start.resume 1
    c.published.length = 4 ∧ ∀ d ∈ c.published, d.concl = goal := by
  decide +kernel

/-- **Every proof of the word is eventually published**, whatever the guide proposed. -/
theorem every_proof (c : Cursor (batchOf (proofs supply goal) guided)) {d : Proof kinds (frame 0)}
    (proves : Proves supply goal d) : ∃ k, d ∈ (c.resume k).published :=
  (proofs supply goal).eventually guided_covers c proves

/-- The letter proved by one letter rule. -/
def letterAt (w : Nat) : Proof kinds (frame 0) := .node (unary .letter (name .a)) w 0 Fin.elim0

/-- The word from two letter proofs, cited in order. -/
def wordAt (i j : Nat) : Proof kinds (frame 0) := .node goal 2 2 ![letterAt i, letterAt j]

theorem letter_ne_word : (unary .letter (name (n := 0) .a) : Judgment kinds (frame 0)) ≠ goal := by decide

/-- Every proof of the letter uses one of the two letter rules and cites nothing. -/
theorem letter_classify : ∀ e : Proof kinds (frame 0), e.valid (PresentationSearch.rules supply) = true →
    e.concl = unary .letter (name .a) → e = letterAt 0 ∨ e = letterAt 1
  | .node c w n ch, valid, concl => by
      simp only [Derivation.concl] at concl
      subst concl
      simp only [Derivation.valid, Bool.and_eq_true] at valid
      obtain ⟨accepted, -⟩ := valid
      have cites : ∀ r : Choice language (frame 0), r.premises = [] →
          (List.ofFn fun i => (ch i).concl) = r.premises → .node (unary .letter (name .a)) w n ch =
            (Derivation.node (unary .letter (name .a)) w 0 Fin.elim0 : Proof kinds (frame 0)) := by
        intro r empty same
        rw [empty, List.ofFn_eq_nil_iff] at same
        subst same
        congr
        funext i
        exact i.elim0
      match w, accepted with
      | 0, accepted =>
          have parts := of_decide_eq_true (by simpa [PresentationSearch.rules, OfferedDerivations.rules, supply]
            using accepted)
          exact .inl (cites _ (by decide) parts.1.symm)
      | 1, accepted =>
          have parts := of_decide_eq_true (by simpa [PresentationSearch.rules, OfferedDerivations.rules, supply]
            using accepted)
          exact .inr (cites _ (by decide) parts.1.symm)
      | 2, accepted =>
          have parts := of_decide_eq_true (by simpa [PresentationSearch.rules, OfferedDerivations.rules, supply]
            using accepted)
          exact absurd parts.2 (by decide)
      | k + 3, accepted =>
          simp [PresentationSearch.rules, OfferedDerivations.rules, supply] at accepted

/-- **There are exactly four proofs of the word.** -/
theorem word_classify (d : Proof kinds (frame 0)) (proves : Proves supply goal d) :
    d = wordAt 0 0 ∨ d = wordAt 0 1 ∨ d = wordAt 1 0 ∨ d = wordAt 1 1 := by
  obtain ⟨valid, concl⟩ := proves
  obtain ⟨c, w, n, ch⟩ := d
  simp only [Derivation.concl] at concl
  subst concl
  simp only [Derivation.valid, Bool.and_eq_true, List.all_eq_true, List.mem_ofFn, id,
    forall_exists_index, forall_apply_eq_imp_iff] at valid
  obtain ⟨accepted, kids⟩ := valid
  match w, accepted with
  | 0, accepted =>
      have parts := of_decide_eq_true (by simpa [PresentationSearch.rules, OfferedDerivations.rules, supply]
        using accepted)
      exact absurd parts.2 (by decide)
  | 1, accepted =>
      have parts := of_decide_eq_true (by simpa [PresentationSearch.rules, OfferedDerivations.rules, supply]
        using accepted)
      exact absurd parts.2 (by decide)
  | k + 3, accepted =>
      simp [PresentationSearch.rules, OfferedDerivations.rules, supply] at accepted
  | 2, accepted =>
      have parts := of_decide_eq_true (by simpa [PresentationSearch.rules, OfferedDerivations.rules, supply]
        using accepted)
      have premises : (List.ofFn fun i => (ch i).concl) =
          [unary .letter (name .a), unary .letter (name .a)] := parts.1.symm.trans (by decide)
      have two : n = 2 := by simpa using congrArg List.length premises
      subst two
      simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq] at premises
      obtain ⟨first, second, -⟩ := premises
      have shape : ∀ i j, ch 0 = letterAt i → ch 1 = letterAt j →
          (Derivation.node goal 2 2 ch : Proof kinds (frame 0)) = wordAt i j := by
        intro i j left right
        unfold wordAt
        congr
        funext k
        match k with
        | 0 => exact left
        | 1 => exact right
      rcases letter_classify (ch 0) (kids 0) first with left | left <;>
        rcases letter_classify (ch 1) (kids 1) second with right | right
      · exact .inl (shape 0 0 left right)
      · exact .inr (.inl (shape 0 1 left right))
      · exact .inr (.inr (.inl (shape 1 0 left right)))
      · exact .inr (.inr (.inr (shape 1 1 left right)))

/-- **A bounded miss and a certified exhaustion of one question.** Before any round nothing is
published although proofs exist, so nothing is exhausted. After one round every proof is
published: the classification of all proofs certifies it, independently of the run. -/
theorem miss_then_exhausted :
    (Cursor.start : Cursor (batchOf (proofs supply goal) guided)).published = [] ∧
      ¬ (Cursor.start : Cursor (batchOf (proofs supply goal) guided)).Exhausts (Proves supply goal) ∧
      (Cursor.start.resume 1 : Cursor (batchOf (proofs supply goal) guided)).Exhausts (Proves supply goal) := by
  have published : ∀ i ∈ [0, 1], ∀ j ∈ [0, 1],
      wordAt i j ∈ (Cursor.start.resume 1 : Cursor (batchOf (proofs supply goal) guided)).published := by
    decide +kernel
  refine ⟨rfl, fun all => ?_, fun d proves => ?_⟩
  · have proves := (proofs supply goal).published_valid guided _ (published 0 (by simp) 0 (by simp))
    exact List.not_mem_nil (all _ proves)
  · rcases word_classify d proves with rfl | rfl | rfl | rfl
    · exact published 0 (by simp) 0 (by simp)
    · exact published 0 (by simp) 1 (by simp)
    · exact published 1 (by simp) 0 (by simp)
    · exact published 1 (by simp) 1 (by simp)

end Examples

#print axioms Examples.descriptions
#print axioms Examples.four_proofs
#print axioms Examples.every_proof
#print axioms Examples.word_classify
#print axioms Examples.miss_then_exhausted
#print axioms expand_indices
#print axioms proofs
#print axioms proves_holds
#print axioms exists_proof

end Mettapedia.GSLT.Control.ResumableSearch.Derivations
