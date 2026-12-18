module

public import Mettapedia.GSLT.Control.ResumableSearch.Stages

/-!
# Representatives compared after transport

A representative names a listed probe and a local witness at the probe's stage. The stage maps
carry local witnesses forward, so representatives at two stages can be one proof: they meet when
some later stage receives both as the same witness. The cursor publishes concrete receipts; the
observation on proofs compares them after transport. `FamilyMapReplayInd` separates the same two
levels for transported records (`Enumeration.carry_iff_published`).

- `Transport`: local witnesses move along stage maps, keeping validity, functorially.
  `Transport.preserving` builds one for any filtered execution whose arrows keep patterns,
  contractions and conversions; arbitrary arrows carry steps to paths, not witnesses.
- `Meet`: two representatives meet at a common later stage. It is reflexive, symmetric, and
  transitive when the index category is filtered (`Meet.trans`), so it defines the proofs.
- `transported_published`: under a cofinal listing, every local witness at every stage has its
  transport to a listed probe published. Composing local enumeration with the listed diagram
  search keeps eventual discovery for proofs compared after transport.
- `proofsExhausted_iff`: a cursor has published every proof exactly when every representative any
  later round publishes meets one already published, though representatives may keep coming.
- `Examples.copy_of_second`: in the growing diagram every published receipt is a copy of a
  representative at the second stage and meets it. The receipt list exhausts at no round
  (`Stages.Examples.never_exhausts`) only because later ranks repeat these proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.ResumableSearch.Stages

open _root_.CategoryTheory
open Mettapedia.GSLT.IndexedOperational Mettapedia.GSLT.IndexedOperational.OperationalColimits
open Mettapedia.GSLT.Control.FilteredEvaluationSearch (Probe Cofinal naturalStages)

/-! ## Transport of local witnesses -/

section Transport

variable {J : Type} [SmallCategory J] {D : J ⥤ OperationalTheory.{0}} {E L : Type}

/-- **Transport of local witnesses** along the stage maps, keeping validity. -/
structure Transport (S : LocalSearch D E L) where
  move : ∀ {k k' : J}, (k ⟶ k') → L → L
  valid : ∀ {k k' : J} (u : k ⟶ k') {a b : (D.obj k).theory.Term} {l : L},
    S.Valid k a b l → S.Valid k' ((D.map u).mapTerm a) ((D.map u).mapTerm b) (move u l)
  move_id : ∀ (k : J) (l : L), move (𝟙 k) l = l
  move_comp : ∀ {k k' k'' : J} (u : k ⟶ k') (v : k' ⟶ k'') (l : L), move (u ≫ v) l = move v (move u l)

variable {S : LocalSearch D E L} (T : Transport S) {i j : J} (probes : Nat → Option (Probe i j))
  (x : (D.obj i).theory.Term) (y : (D.obj j).theory.Term)

/-- **Two representatives meet**: some later stage receives both witnesses as one. -/
def Meet (r r' : Nat × L) : Prop :=
  ∃ p p' : Probe i j, probes r.1 = some p ∧ probes r'.1 = some p' ∧
    ∃ (m : J) (u : p.stage ⟶ m) (u' : p'.stage ⟶ m), T.move u r.2 = T.move u' r'.2

theorem Meet.refl {r : Nat × L} {p : Probe i j} (listed : probes r.1 = some p) : Meet T probes r r :=
  ⟨p, p, listed, listed, p.stage, 𝟙 _, 𝟙 _, rfl⟩

theorem Meet.symm {r r' : Nat × L} (meet : Meet T probes r r') : Meet T probes r' r := by
  obtain ⟨p, p', listed, listed', m, u, u', same⟩ := meet
  exact ⟨p', p, listed', listed, m, u', u, same.symm⟩

/-- **Meeting is transitive in a filtered diagram**: two meeting stages have a common later stage,
and the two arrows into it from the middle representative's stage are equalized further on. -/
theorem Meet.trans [IsFilteredOrEmpty J] {r r' r'' : Nat × L} (first : Meet T probes r r')
    (second : Meet T probes r' r'') : Meet T probes r r'' := by
  obtain ⟨p, p', listed, listed', m, u, u', same⟩ := first
  obtain ⟨q', q'', middle, listed'', m', v', v'', same'⟩ := second
  obtain rfl : p' = q' := Option.some.inj (listed'.symm.trans middle)
  obtain ⟨k, f, g, -⟩ := IsFilteredOrEmpty.cocone_objs m m'
  obtain ⟨k', h, commutes⟩ := IsFilteredOrEmpty.cocone_maps (u' ≫ f) (v' ≫ g)
  refine ⟨p, q'', listed, listed'', k', u ≫ f ≫ h, v'' ≫ g ≫ h, ?_⟩
  have key : T.move ((u' ≫ f) ≫ h) r'.2 = T.move ((v' ≫ g) ≫ h) r'.2 := by rw [commutes]
  simp only [T.move_comp] at key ⊢
  rw [same, key, same']

/-- **Every local witness is published after transport.** Under a cofinal listing, a witness
between the terms carried to any stage moves to a listed probe, where the cursor publishes it. -/
theorem transported_published [DecidableEq L] (cofinal : Cofinal probes) {s : Schedule (Nat × E)}
    (covers : s.Covers) (c : Cursor (batchOf (search S probes x y) s)) {k : J} (f : i ⟶ k) (g : j ⟶ k)
    {l : L} (valid : S.Valid k ((D.map f).mapTerm x) ((D.map g).mapTerm y) l) :
    ∃ (n : Nat) (p : Probe i j) (u : k ⟶ p.stage), probes n = some p ∧
      ∃ m, (n, T.move u l) ∈ (c.resume m).published := by
  obtain ⟨n, p, listed, u, hf, hg⟩ := cofinal ⟨k, f, g⟩
  have moved := T.valid u valid
  have atProbe : S.Valid p.stage ((D.map p.first).mapTerm x) ((D.map p.second).mapTerm y) (T.move u l) := by
    change f ≫ u = p.first at hf
    change g ≫ u = p.second at hg
    rw [← hf, ← hg, D.map_comp, D.map_comp]
    exact moved
  obtain ⟨m, seen⟩ := (search S probes x y).eventually covers c
    (show Represents S probes x y (n, T.move u l) from ⟨p, listed, atProbe⟩)
  exact ⟨n, p, u, listed, m, seen⟩

/-- A local witness at a stage reaches a representative: both move to one witness at a later
stage. -/
def Reaches (k : J) (l : L) (r : Nat × L) : Prop :=
  ∃ p : Probe i j, probes r.1 = some p ∧ ∃ (m : J) (u : k ⟶ m) (u' : p.stage ⟶ m), T.move u l = T.move u' r.2

/-- **Every proof of the question is published**: every local witness, at any stage between the
terms carried there, reaches a published representative. -/
abbrev ProofsExhausted [DecidableEq L] {s : Schedule (Nat × E)} (c : Cursor (batchOf (search S probes x y) s)) :
    Prop :=
  ∀ (k : J) (f : i ⟶ k) (g : j ⟶ k) (l : L), S.Valid k ((D.map f).mapTerm x) ((D.map g).mapTerm y) l →
    ∃ r ∈ c.published, Reaches T probes k l r

/-- **Exhausting the proofs is stability up to meeting.** Under a cofinal listing and a covering
schedule, a cursor has published every proof exactly when every representative published at any
later round meets one already published. Representatives themselves may keep coming. -/
theorem proofsExhausted_iff [DecidableEq L] (cofinal : Cofinal probes) {s : Schedule (Nat × E)} (covers : s.Covers)
    (c : Cursor (batchOf (search S probes x y) s)) :
    ProofsExhausted T probes x y c ↔
      ∀ (k : Nat) (r : Nat × L), r ∈ (c.resume k).published → ∃ r' ∈ c.published, Meet T probes r r' := by
  constructor
  · intro all k r seen
    obtain ⟨p, listed, valid⟩ := (search S probes x y).published_valid _ (c.resume k) seen
    obtain ⟨r', inside, p', listed', m, u, u', same⟩ := all p.stage p.first p.second r.2 valid
    exact ⟨r', inside, p, p', listed, listed', m, u, u', same⟩
  · intro stable k f g l valid
    obtain ⟨n, p, u, listed, m, seen⟩ := transported_published T probes x y cofinal covers c f g valid
    obtain ⟨r', inside, p₁, p', listed₁, listed', m', w, w', same⟩ := stable m _ seen
    obtain rfl : p₁ = p := Option.some.inj (listed₁.symm.trans listed)
    exact ⟨r', inside, p', listed', m', u ≫ w, w', (T.move_comp u w l).trans same⟩

end Transport

/-! ## Diagrams whose arrows keep witnesses -/

section Preserving

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness

theorem walk_mono {X E : Type} {Step Step' : X → E → X → Prop} (keep : ∀ {x e y}, Step x e y → Step' x e y) :
    ∀ {x : X} {path : List (E × X)} {z : X}, Walk Step x path z → Walk Step' x path z
  | _, [], _, same => same
  | _, (_, _) :: _, _, ⟨step, rest⟩ => ⟨keep step, walk_mono keep rest⟩

/-- **Transport for diagrams whose arrows keep witnesses.** When every arrow is the identity on
patterns and carries each contraction and each conversion of its source stage to its target
stage, local witnesses move unchanged. An arbitrary arrow of a filtered execution carries a step
to a path of the target, not a witness to a witness, so it gives no transport by itself. -/
def Transport.preserving {J : Type} [SmallCategory J] (D : FilteredExecution.Diagram J) (hints : J → List Pattern)
    (keeps : ∀ {k k' : J} (u : k ⟶ k') (a : Pattern), (D.arrow u).mapTerm a = a)
    (contracts : ∀ {k k' : J} (_ : k ⟶ k') {a : Pattern} {e : Pattern × Witness} {b : Pattern},
      Contraction (D.stage k) a e b → Contraction (D.stage k') a e b)
    (converts : ∀ {k k' : J} (_ : k ⟶ k') {a b : Pattern},
      Equivalent (D.stage k).provider (D.stage k).language a b →
        Equivalent (D.stage k').provider (D.stage k').language a b) :
    Transport (authored D hints) where
  move _ l := l
  valid := by
    intro k k' u a b l valid
    obtain ⟨walk, last⟩ := valid
    have ka : (D.system.map u).mapTerm a = a := keeps u a
    have kb : (D.system.map u).mapTerm b = b := keeps u b
    rw [ka, kb]
    exact ⟨walk_mono (contracts u) walk, converts u last⟩
  move_id _ _ := rfl
  move_comp _ _ _ := rfl

end Preserving

/-! ## The growing diagram -/

namespace Examples

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FilteredExecution.Examples (growing early early_eq early_no_step)
open Mettapedia.GSLT.Compilation.Correctness.FairExecution.Examples (aliases)
open Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence.Controls (atom)

local instance : DecidableEq Witness := witnessEq

/-- A witness at the first stage has no step: its language has no rule. -/
theorem first_empty {a b : Pattern} {l : List ((Pattern × Witness) × Pattern)}
    (valid : (authored growing aliases).Valid 0 a b l) : l = [] ∧ a = b := by
  obtain ⟨walk, last⟩ := valid
  cases l with
  | nil => exact ⟨rfl, early_eq last⟩
  | cons step rest =>
      obtain ⟨⟨r, w⟩, c⟩ := step
      obtain ⟨⟨pre, fire⟩, _⟩ := walk
      exact (early_no_step ⟨r, c, pre, ⟨w, fire⟩, (equivalentSetoid early.provider early.language).iseqv.refl c⟩).elim

/-- The arrows of the growing diagram carry contractions: the first stage has none, and every
later stage has the same language. -/
theorem growing_contracts {k k' : Nat} (u : k ⟶ k') {a : Pattern} {e : Pattern × Witness} {b : Pattern}
    (step : Contraction (growing.stage k) a e b) : Contraction (growing.stage k') a e b := by
  cases k with
  | zero =>
      obtain ⟨pre, fire⟩ := step
      exact (early_no_step ⟨e.1, b, pre, ⟨e.2, fire⟩,
        (equivalentSetoid early.provider early.language).iseqv.refl b⟩).elim
  | succ k =>
      cases k' with
      | zero => exact absurd (leOfHom u) (Nat.not_succ_le_zero k)
      | succ k' => exact step

/-- The arrows of the growing diagram carry conversions. -/
theorem growing_converts {k k' : Nat} (u : k ⟶ k') {a b : Pattern}
    (same : Equivalent (growing.stage k).provider (growing.stage k).language a b) :
    Equivalent (growing.stage k').provider (growing.stage k').language a b := by
  cases k with
  | zero =>
      obtain rfl := early_eq same
      exact (equivalentSetoid (growing.stage k').provider (growing.stage k').language).iseqv.refl a
  | succ k =>
      cases k' with
      | zero => exact absurd (leOfHom u) (Nat.not_succ_le_zero k)
      | succ k' => exact same

/-- **Witnesses move unchanged**, by the general construction for arrows that keep witnesses. -/
def unchanged : Transport (authored growing aliases) :=
  Transport.preserving growing aliases (fun _ _ => rfl) growing_contracts growing_converts

theorem stage_listed (n : Nat) :
    naturalStages 0 0 n = some ⟨n, homOfLE (Nat.zero_le _), homOfLE (Nat.zero_le _)⟩ := by
  simp [naturalStages]

/-- **Every published receipt is a copy of a representative at the second stage**, and meets
it. Later ranks repeat these proofs; they add none. -/
theorem copy_of_second (c : Cursor (batchOf question (Schedule.diagonal ranks)))
    {r : Nat × List ((Pattern × Witness) × Pattern)} (published : r ∈ c.published) :
    Represents (authored growing aliases) (naturalStages 0 0) (atom "Ask") (atom "Done") (1, r.2) ∧
      Meet unchanged (naturalStages 0 0) r (1, r.2) := by
  obtain ⟨p, listed, valid⟩ := question.published_valid _ c published
  have later : 1 ≤ r.1 := (later_only c).2 0 r (show r ∈ (c.resume 0).published from published)
  have stage : p.stage = r.1 := naturalStages_stage listed
  obtain ⟨at_, first, second⟩ := p
  simp only at stage
  subst stage
  obtain ⟨n, rest⟩ := r
  simp only at later listed valid first second ⊢
  cases n with
  | zero => omega
  | succ n =>
      refine ⟨⟨⟨1, homOfLE (Nat.zero_le _), homOfLE (Nat.zero_le _)⟩, stage_listed 1, valid⟩,
        _, _, listed, stage_listed 1, n + 1, 𝟙 _, homOfLE later, rfl⟩

end Examples

#print axioms Meet.refl
#print axioms Meet.symm
#print axioms Meet.trans
#print axioms transported_published
#print axioms proofsExhausted_iff
#print axioms Transport.preserving
#print axioms Examples.first_empty
#print axioms Examples.growing_contracts
#print axioms Examples.growing_converts
#print axioms Examples.unchanged
#print axioms Examples.copy_of_second

end Mettapedia.GSLT.Control.ResumableSearch.Stages
