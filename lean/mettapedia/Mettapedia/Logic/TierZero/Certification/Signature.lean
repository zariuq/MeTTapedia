module

public import Mettapedia.TypeTheory.JudgmentDerivationExtension
public import Mettapedia.OSLF.NativeTypes.Certificates.FiniteTree
public import Mettapedia.Logic.Derivation
public import Mettapedia.Logic.TierZero.Kernel

/-!
# Provability is the truncation of the generated derivations

Over a judgment signature (`JudgmentDerivation.Signature`), whose rules may have premise
positions of any type, so that derivations may branch infinitely, provability
`Signature.Provable S j` is `Nonempty (Derivation S j)`: the proof-irrelevant judgment "some
derivation exists", which is what an LCF kernel's abstract theorem type records. The derivations
themselves are the proof-relevant objects a de Bruijn checker reads.

## Results

* **Provability is the least closed predicate.** It is closed under the rules
  (`Signature.Provable.rule`), it has an induction principle (`Signature.Provable.induction`), it
  is the least predicate closed under the rules (`Signature.provable_iff_forall_closed`), and it is
  the image of the conclusion map from derivations (`Signature.range_conclusion`).
* **Extending a signature only adds theorems** (`Extension.provable_mono`). An extension is
  conservative exactly when its added rules are admissible, that is, when the original provability
  is closed under them (`Extension.conservative_iff`, `Extension.provable_cut`).
* **Axioms are premise-free added rules** (`Signature.axioms`). Every axiom is provable in the
  extension (`Signature.provable_axiom`), and the extension is conservative exactly when every
  axiom was already provable (`Signature.axioms_conservative_iff`). Hypotheses are axioms of a
  special kind.
* **The finitary instances are finite presentations** (`Certificates.Presentation`), read through
  their signatures. A finitary rule relation (`ofRules`) has the derivability of `Logic.Derives` as
  its provability (`derives_iff`); so does a decidable rule interface (`ofWitness`,
  `ofWitness_provable_iff`). A tier-0 presentation with hypotheses (`ofPresentation`), whose
  side-condition premises occupy no premise position, has tier-0 derivability as its provability
  (`derivable_iff_provable`), and the tier-0 checker accepts some certificate of a goal exactly
  when the goal is provable (`check_iff_provable`).

Controls (`Controls`): a signature with two rules concluding one judgment has two different
derivations of it but one provability; an unprovable judgment becomes provable once it is added
as an axiom, and adding a provable judgment as an axiom changes no provability.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.JudgmentDerivation

universe u

/-! ## Provability -/

namespace Signature

variable (S : Signature.{u})

/-- **Provability**: the propositional truncation of the generated derivations. -/
def Provable (j : S.Judgment) : Prop := Nonempty (Derivation S j)

/-- Provability is closed under the rules. -/
theorem Provable.rule {j : S.Judgment} (r : S.Rule j)
    (premises : ∀ p, S.Provable (S.hypothesis r p)) : S.Provable j :=
  ⟨.node r fun p => Classical.choice (premises p)⟩

/-- Induction over provability: a property of conclusions closed under the rules. -/
theorem Provable.induction {motive : S.Judgment → Prop}
    (step : ∀ (j : S.Judgment) (r : S.Rule j), (∀ p, motive (S.hypothesis r p)) → motive j)
    {j : S.Judgment} (h : S.Provable j) : motive j := by
  obtain ⟨d⟩ := h
  induction d with
  | node r _ ih => exact step _ r ih

/-- A predicate is **closed** under the signature when every rule whose premises satisfy it has a
conclusion that satisfies it. -/
def Closed (M : S.Judgment → Prop) : Prop :=
  ∀ (j : S.Judgment) (r : S.Rule j), (∀ p, M (S.hypothesis r p)) → M j

theorem provable_closed : S.Closed S.Provable := fun _ r h => Provable.rule S r h

/-- **Provability is the least closed predicate.** -/
theorem provable_iff_forall_closed (j : S.Judgment) :
    S.Provable j ↔ ∀ M : S.Judgment → Prop, S.Closed M → M j :=
  ⟨fun h M closed => Provable.induction S (motive := M) closed h,
    fun h => h S.Provable S.provable_closed⟩

/-- A judgment that no rule concludes is not provable. -/
theorem not_provable_of_isEmpty {j : S.Judgment} (isEmpty : IsEmpty (S.Rule j)) :
    ¬ S.Provable j := by
  rintro ⟨d⟩
  cases d with
  | node r _ => exact isEmpty.false r

/-- **Provability is the image of the conclusion map from derivations.** -/
theorem range_conclusion :
    Set.range (fun d : Σ j, Derivation S j => d.1) = {j | S.Provable j} := by
  ext j
  constructor
  · rintro ⟨⟨k, d⟩, rfl⟩
    exact ⟨d⟩
  · rintro ⟨d⟩
    exact ⟨⟨j, d⟩, rfl⟩

end Signature

/-! ## Extensions -/

namespace Extension

variable {S : Signature.{u}} (E : Extension S)

/-- **Extending a signature only adds theorems.** -/
theorem provable_mono {j : S.Judgment} (h : S.Provable j) : E.signature.Provable j :=
  h.elim fun d => ⟨E.original d⟩

/-- **Cut**: if every added rule is admissible, that is, the original provability is closed under
the added rules, the extension proves nothing new. -/
theorem provable_cut (admissible : E.addedSignature.Closed S.Provable) {j : S.Judgment}
    (h : E.signature.Provable j) : S.Provable j := by
  refine Signature.Provable.induction E.signature (motive := S.Provable) ?_ h
  rintro k (r | r) ih
  · exact Signature.Provable.rule S r ih
  · exact admissible k r ih

/-- **An extension is conservative exactly when every added rule is admissible.** -/
theorem conservative_iff :
    (∀ j, E.signature.Provable j → S.Provable j) ↔ E.addedSignature.Closed S.Provable := by
  constructor
  · intro conservative j r premises
    exact conservative j (Signature.Provable.rule E.signature (.inr r) fun p =>
      E.provable_mono (premises p))
  · intro admissible j
    exact E.provable_cut admissible

end Extension

/-! ## Axioms -/

namespace Signature

/-- The extension of `S` by **axioms** `X`: one premise-free added rule at `j` for each
`x : X j`. -/
def axioms (S : Signature.{u}) (X : S.Judgment → Type u) : Extension S where
  Rule := X
  Premise _ := PEmpty
  hypothesis _ e := e.elim

variable {S : Signature.{u}}

/-- Every axiom is provable in the extension. -/
theorem provable_axiom {X : S.Judgment → Type u} {j : S.Judgment} (x : X j) :
    (S.axioms X).signature.Provable j :=
  Provable.rule _ (.inr x) fun e => e.elim

/-- **Cut for axioms**: if every axiom is already provable, the extension proves nothing new. -/
theorem axioms_cut {X : S.Judgment → Type u} (axiomsProvable : ∀ j, X j → S.Provable j)
    {j : S.Judgment} (h : (S.axioms X).signature.Provable j) : S.Provable j :=
  (S.axioms X).provable_cut (fun k x _ => axiomsProvable k x) h

/-- **An extension by axioms is conservative exactly when every axiom was already provable.** -/
theorem axioms_conservative_iff (X : S.Judgment → Type u) :
    (∀ j, (S.axioms X).signature.Provable j → S.Provable j) ↔ ∀ j, X j → S.Provable j :=
  ⟨fun conservative j x => conservative j (provable_axiom x), fun h _ => axioms_cut h⟩

/-- An axiom that the signature does not prove makes the extension prove strictly more. -/
theorem axioms_strict {X : S.Judgment → Type u} {j : S.Judgment} (x : X j)
    (unprovable : ¬ S.Provable j) : (S.axioms X).signature.Provable j ∧ ¬ S.Provable j :=
  ⟨provable_axiom x, unprovable⟩

end Signature

end Mettapedia.TypeTheory.JudgmentDerivation

namespace Mettapedia.Logic.TierZero.Certification

open Mettapedia.TypeTheory Mettapedia.TypeTheory.JudgmentDerivation Mettapedia.OSLF.NativeTypes

universe u

/-! ## Finitary instances: finite presentations -/

section Instances

variable {J : Type u}

/-- The finite presentation of a finitary rule relation: a rule is an instance `(ps, j)` with
`rules ps j`, concluding `j` from the premises `ps` in order. -/
def ofRules (rules : List J → J → Prop) : Certificates.Presentation.{u} where
  Judgment := J
  Rule := {x : List J × J // rules x.1 x.2}
  conclusion x := x.1.2
  premises x := x.1.1

/-- **The derivability of `Logic.Derives` is the provability of `ofRules`.** -/
theorem derives_iff (rules : List J → J → Prop) (j : J) :
    Mettapedia.Logic.Derives rules j ↔ (ofRules rules).signature.Provable j := by
  constructor
  · intro h
    induction h with
    | node premises conclusion rule _ ih =>
        exact Signature.Provable.rule (ofRules rules).signature (j := conclusion)
          ⟨⟨(premises, conclusion), rule⟩, rfl⟩ fun p => ih _ (List.get_mem _ p.down)
  · intro h
    refine Signature.Provable.induction (ofRules rules).signature
      (motive := Mettapedia.Logic.Derives rules) ?_ h
    rintro k ⟨⟨⟨ps, c⟩, hps⟩, rfl⟩ ih
    refine .node ps c hps fun p mem => ?_
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem
    exact ih ⟨i⟩

/-- The finite presentation of a decidable rule interface: a rule is a witness together with the
premises and the conclusion that the interface's test accepts. Its derivations are the valid
certificates of `Logic.Derivation` (`DeBruijn.validEquiv`). -/
def ofWitness {rules : List J → J → Prop} (I : Mettapedia.Logic.RuleWitness.{u, u} rules) :
    Certificates.Presentation.{u} where
  Judgment := J
  Rule := {x : I.W × List J × J // I.isInstance x.1 x.2.1 x.2.2 = true}
  conclusion x := x.1.2.2
  premises x := x.1.2.1

theorem ofWitness_provable_iff {rules : List J → J → Prop}
    (I : Mettapedia.Logic.RuleWitness.{u, u} rules) (j : J) :
    (ofWitness I).signature.Provable j ↔ (ofRules rules).signature.Provable j := by
  rw [← derives_iff]
  constructor
  · intro h
    refine Signature.Provable.induction (ofWitness I).signature
      (motive := Mettapedia.Logic.Derives rules) ?_ h
    rintro k ⟨⟨⟨w, ps, c⟩, accepted⟩, rfl⟩ ih
    refine .node ps c (I.sound w ps c accepted) fun p mem => ?_
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem
    exact ih ⟨i⟩
  · intro h
    induction h with
    | node premises conclusion rule _ ih =>
        obtain ⟨w, accepted⟩ := I.complete premises conclusion rule
        exact Signature.Provable.rule (ofWitness I).signature (j := conclusion)
          ⟨⟨(w, premises, conclusion), accepted⟩, rfl⟩ fun p => ih _ (List.get_mem _ p.down)

/-- The finite presentation of a tier-0 presentation with hypotheses: a rule is either a rule
instance `(r, a)` with its premises and conclusion, whose premise positions are its premises that
are not side conditions, or a hypothesis, with no premise. -/
def ofPresentation (P : Presentation.{u}) (hyps : List P.J) : Certificates.Presentation.{u} where
  Judgment := P.J
  Rule := {x : P.R × P.A × List P.J × P.J // P.inst x.1 x.2.1 = some (x.2.2.1, x.2.2.2)} ⊕
    {j : P.J // j ∈ hyps}
  conclusion
    | .inl x => x.1.2.2.2
    | .inr h => h.1
  premises
    | .inl x => x.1.2.2.1.filter fun p => !P.side p
    | .inr _ => []

/-- **Tier-0 derivability is the provability of `ofPresentation`.** -/
theorem derivable_iff_provable (P : Presentation.{u}) (hyps : List P.J) (j : P.J) :
    Derivable P hyps j ↔ (ofPresentation P hyps).signature.Provable j := by
  constructor
  · intro h
    induction h with
    | hyp mem =>
        exact Signature.Provable.rule _ ⟨.inr ⟨_, mem⟩, rfl⟩ fun p => p.down.elim0
    | @rule r a ps c hi _ ih =>
        refine Signature.Provable.rule (ofPresentation P hyps).signature (j := c)
          ⟨.inl ⟨(r, a, ps, c), hi⟩, rfl⟩ fun p => ?_
        have mem := List.get_mem (ps.filter fun p => !P.side p) p.down
        rw [List.mem_filter, Bool.not_eq_true'] at mem
        exact ih _ mem.1 mem.2
  · intro h
    refine Signature.Provable.induction (ofPresentation P hyps).signature
      (motive := Derivable P hyps) ?_ h
    rintro k ⟨⟨⟨r, a, ps, c⟩, hi⟩ | ⟨h, mem⟩, rfl⟩ ih
    · refine Derivable.rule hi fun p mem notSide => ?_
      have kept : p ∈ ps.filter fun p => !P.side p := by
        rw [List.mem_filter, Bool.not_eq_true']
        exact ⟨mem, notSide⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp kept
      exact ih ⟨i⟩
    · exact Derivable.hyp mem

/-- **The tier-0 checker accepts a certificate of a goal exactly when the goal is provable**: its
proof lists are certificates for the derivations of `ofPresentation`. -/
theorem check_iff_provable (P : Presentation.{u}) [DecidableEq P.J] (hyps : List P.J)
    (goal : P.J) :
    (∃ proof root, check (P := P) hyps proof root goal = true) ↔
      (ofPresentation P hyps).signature.Provable goal :=
  (check_iff_derivable hyps goal).trans (derivable_iff_provable P hyps goal)

end Instances

/-! ## Controls -/

namespace Controls

/-- Two judgments `a` and `b`. -/
inductive Jd where
  | a | b
  deriving DecidableEq

/-- Two premise-free rules conclude `a`; nothing concludes `b`. -/
def twice : Signature.{0} where
  Judgment := Jd
  Rule
    | .a => Bool
    | .b => Empty
  Premise _ := Empty
  hypothesis _ e := e.elim

/-- The two derivations of `a`. -/
def first : JudgmentDerivation.Derivation twice .a :=
  .node (S := twice) (judgment := .a) true fun e => e.elim
def second : JudgmentDerivation.Derivation twice .a :=
  .node (S := twice) (judgment := .a) false fun e => e.elim

/-- **Two different derivations** of `a` (proof relevance) ... -/
theorem first_ne_second : first ≠ second :=
  fun h => Bool.noConfusion (JudgmentDerivation.Derivation.node.inj h).1

/-- ... **one provability** of `a` (proof irrelevance). -/
theorem a_provable : twice.Provable .a := ⟨first⟩

/-- `b` is not provable: no rule concludes it. -/
theorem b_unprovable : ¬ twice.Provable .b :=
  Signature.not_provable_of_isEmpty twice (inferInstanceAs (IsEmpty Empty))

/-- Adding `b` as an axiom makes it provable: the extension is not conservative. -/
theorem b_provable_with_axiom :
    (twice.axioms fun j => PLift (j = .b)).signature.Provable .b ∧ ¬ twice.Provable .b :=
  Signature.axioms_strict (S := twice) (X := fun j => PLift (j = .b)) ⟨rfl⟩ b_unprovable

/-- Adding `a` as an axiom changes no provability: `a` was provable. -/
theorem a_axiom_conservative (j : Jd) :
    (twice.axioms fun j => PLift (j = .a)).signature.Provable j ↔ twice.Provable j :=
  ⟨Signature.axioms_cut fun k x => by cases x.down; exact a_provable,
    (twice.axioms _).provable_mono⟩

end Controls

end Mettapedia.Logic.TierZero.Certification
