module

public import Mettapedia.Logic.TierZero.Certification.Signature
public import Mettapedia.Logic.DerivationGraph

/-!
# LCF kernels: rule algebras behind an abstraction barrier

An **LCF kernel** for a judgment signature is a rule algebra (`JudgmentDerivation.Algebra`): a
family `Carrier j` of theorem values for each judgment `j` (ML's abstract type `thm`, fibred over
its conclusion), and for each rule an operation `conclude` taking theorems of the premises to a
theorem of the conclusion. The **abstraction barrier** is the requirement that clients obtain
theorem values only through these operations; the theorems they can hold are then the
`Algebra.Reachable` ones.

## Results

* **The barrier realises the image of the generated algebra.** The interpretation of
  derivations, `interpret`, is onto the reachable theorems (`Algebra.reachable_iff`), and
  homomorphisms preserve reachability (`Hom.reachable`).
* **Soundness and completeness relative to the rules**, for every algebra whatever its carrier:
  a reachable theorem has a provable conclusion (`Algebra.Reachable.provable`), and every provable
  judgment is the conclusion of a reachable theorem (`Algebra.exists_reachable`). Nothing here
  mentions a proof object: correct by construction.
* **Every algebra lies between two extremes.** The generated algebra (theorems are derivations)
  is the de Bruijn end; the truncation (`Algebra.truncation`, at most one theorem per judgment) is
  the pure LCF end. An algebra's equality on theorems is a quotient of derivations
  (`Algebra.Identifies`): the identity at one end (`Algebra.generated_identifies_iff`), everything
  at the other (`Algebra.truncation_identifies`). The shared theorem type
  `DerivationGraph.CheckedJudgment` realises the truncation (`checkedJudgment_iff`).
* **Proofs forgotten cannot be recovered compositionally.** An algebra that identifies two
  different derivations has no homomorphism to the generated algebra
  (`Algebra.no_hom_to_generated`); in particular the truncation has none as soon as a judgment has
  two derivations.
* **Recording inside the barrier is faithful by construction.** The recording algebra
  (`Algebra.record`) pairs each theorem with its derivation (`interpret_record`); every reachable
  pair carries a derivation that interprets to its theorem (`Algebra.record_faithful`). Every LCF
  kernel is thus instrumented to emit derivations, which a de Bruijn checker rechecks
  (`DeBruijn.record_elaborates`).
* **Clients and parametricity.** A client polymorphic in the algebra (`Client`) is sound by
  instantiation at the truncation (`Client.sound`, no parametricity used) and yields a derivation
  by instantiation at the generated algebra (`Client.proof`). That this derivation is what the
  client computed at every other algebra is naturality (`Client.Natural`), which holds exactly for
  the clients given by a derivation (`Client.natural_iff`); Lean's classical logic admits a client
  that is not natural (`Controls.peek_not_natural`). So proof recording belongs inside the kernel,
  not in a reconstruction from clients.
* **A forged theorem is an unrecorded axiom.** An algebra with one more operation making theorems
  of the judgments in `X` is an algebra of the extension by the axioms `X` (`Algebra.leak`, built
  from the extension's local operations); clients then reach every axiom (`Algebra.forge`) and, if
  one is unprovable, the kernel is unsound for the original signature (`Algebra.leak_unsound`). An
  exposed constructor `mk_thm` reaches every judgment (`Algebra.mkThm_reaches`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.JudgmentDerivation

universe u v w

variable {S : Signature.{u}}

/-! ## Reachability -/

namespace Algebra

section Reachability

variable (A : Algebra.{u, v} S)

/-- All theorem values together, ML's `thm`; the first component is the conclusion. -/
abbrev Value := Σ j, A.Carrier j

/-- **The theorems clients can hold**: those built by the rule operations from theorems clients
can hold. -/
inductive Reachable : {j : S.Judgment} → A.Carrier j → Prop
  | conclude {j : S.Judgment} (r : S.Rule j)
      (args : (p : S.Premise r) → A.Carrier (S.hypothesis r p)) :
      (∀ p, Reachable (args p)) → Reachable (A.conclude r args)

theorem reachable_interpret {j : S.Judgment} (d : Derivation S j) :
    A.Reachable (interpret A d) := by
  induction d with
  | node r premises ih =>
      rw [interpret_node]
      exact .conclude r _ ih

/-- **The barrier realises the image of the generated algebra**: a theorem is reachable exactly
when some derivation interprets to it. -/
theorem reachable_iff {j : S.Judgment} (t : A.Carrier j) :
    A.Reachable t ↔ ∃ d : Derivation S j, interpret A d = t := by
  constructor
  · intro h
    induction h with
    | conclude r args _ ih =>
        choose premises same using ih
        refine ⟨.node r premises, ?_⟩
        rw [interpret_node]
        congr 1
        funext p
        exact same p
  · rintro ⟨d, rfl⟩
    exact A.reachable_interpret d

/-- **LCF soundness**: a theorem a client can hold has a provable conclusion. -/
theorem Reachable.provable {A : Algebra.{u, v} S} {j : S.Judgment} {t : A.Carrier j}
    (h : A.Reachable t) : S.Provable j :=
  ((A.reachable_iff t).mp h).elim fun d _ => ⟨d⟩

/-- **LCF completeness**: every provable judgment is the conclusion of a reachable theorem. -/
theorem exists_reachable {j : S.Judgment} (h : S.Provable j) :
    ∃ t : A.Carrier j, A.Reachable t :=
  h.elim fun d => ⟨interpret A d, A.reachable_interpret d⟩

/-- The theorems an LCF kernel lets clients hold have exactly the provable conclusions. -/
theorem exists_reachable_iff (j : S.Judgment) :
    (∃ t : A.Carrier j, A.Reachable t) ↔ S.Provable j :=
  ⟨fun ⟨_, h⟩ => h.provable, A.exists_reachable⟩

end Reachability

end Algebra

/-- Homomorphisms preserve reachability. -/
theorem Hom.reachable {A : Algebra.{u, v} S} {B : Algebra.{u, w} S} (h : Hom A B)
    {j : S.Judgment} {t : A.Carrier j} (ht : A.Reachable t) : B.Reachable (h.map t) := by
  obtain ⟨d, rfl⟩ := (A.reachable_iff t).mp ht
  rw [interpret_naturality]
  exact B.reachable_interpret d

/-! ## The truncation, and identified derivations -/

namespace Algebra

variable (S) in
/-- **The truncation**: one theorem value at a judgment exactly when it is provable. -/
def truncation : Algebra.{u, v} S where
  Carrier j := ULift.{v} (PLift (S.Provable j))
  conclude r args := ⟨⟨Signature.Provable.rule S r fun p => (args p).down.down⟩⟩

instance truncation_subsingleton (j : S.Judgment) :
    Subsingleton ((truncation S : Algebra.{u, v} S).Carrier j) :=
  ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ => rfl⟩

theorem truncation_nonempty_iff (j : S.Judgment) :
    Nonempty ((truncation S : Algebra.{u, v} S).Carrier j) ↔ S.Provable j :=
  ⟨fun ⟨t⟩ => t.down.down, fun h => ⟨⟨⟨h⟩⟩⟩⟩

/-- Every theorem value of the truncation is reachable. -/
theorem truncation_reachable {j : S.Judgment} (t : (truncation S : Algebra.{u, v} S).Carrier j) :
    (truncation S : Algebra.{u, v} S).Reachable t := by
  obtain ⟨d⟩ := t.down.down
  have reached := (truncation S : Algebra.{u, v} S).reachable_interpret d
  rwa [Subsingleton.elim (interpret (truncation S : Algebra.{u, v} S) d) t] at reached

/-- Two derivations are **identified** by an algebra when they interpret to the same theorem
value. -/
def Identifies (A : Algebra.{u, v} S) {j : S.Judgment} (d d' : Derivation S j) : Prop :=
  interpret A d = interpret A d'

theorem generated_identifies_iff {j : S.Judgment} (d d' : Derivation S j) :
    (generated S).Identifies d d' ↔ d = d' := by
  unfold Identifies
  rw [interpret_generated, interpret_generated]

theorem truncation_identifies {j : S.Judgment} (d d' : Derivation S j) :
    (truncation S : Algebra.{u, v} S).Identifies d d' :=
  Subsingleton.elim _ _

/-- **Proofs forgotten are not recovered compositionally**: an algebra that identifies two
different derivations has no homomorphism to the generated algebra. -/
theorem no_hom_to_generated (A : Algebra.{u, v} S) {j : S.Judgment} {d d' : Derivation S j}
    (different : d ≠ d') (same : A.Identifies d d') : IsEmpty (Hom A (generated S)) := by
  refine ⟨fun h => different ?_⟩
  have left := interpret_naturality h d
  have right := interpret_naturality h d'
  rw [interpret_generated] at left right
  rw [← left, ← right, same]

/-- The pure LCF end has no homomorphism to the generated algebra once a judgment has two
derivations. -/
theorem truncation_no_hom_to_generated {j : S.Judgment} {d d' : Derivation S j}
    (different : d ≠ d') : IsEmpty (Hom (truncation S : Algebra.{u, v} S) (generated S)) :=
  no_hom_to_generated _ different (truncation_identifies d d')

/-! ## Recording inside the barrier -/

/-- **The recording algebra**: each theorem value carries the derivation that built it. -/
def record (A : Algebra.{u, v} S) : Algebra.{u, max v u} S where
  Carrier j := A.Carrier j × Derivation S j
  conclude r args := (A.conclude r fun p => (args p).1, .node r fun p => (args p).2)

/-- Forgetting the recorded derivation is a homomorphism onto the algebra. -/
def recordForget (A : Algebra.{u, v} S) : Hom A.record A where
  map x := x.1
  map_conclude _ _ := rfl

/-- Keeping only the recorded derivation is a homomorphism to the generated algebra. -/
def recordProof (A : Algebra.{u, v} S) : Hom A.record (generated S) where
  map x := x.2
  map_conclude _ _ := rfl

end Algebra

/-- The recording algebra interprets a derivation as its theorem together with itself. -/
theorem interpret_record (A : Algebra.{u, v} S) {j : S.Judgment} (d : Derivation S j) :
    interpret A.record d = (interpret A d, d) :=
  Prod.ext (interpret_naturality A.recordForget d)
    ((interpret_naturality A.recordProof d).trans (interpret_generated d))

namespace Algebra

/-- **Recording inside the barrier is faithful**: the derivation a reachable recorded theorem
carries interprets to its theorem. -/
theorem record_faithful (A : Algebra.{u, v} S) {j : S.Judgment} {x : A.record.Carrier j}
    (h : A.record.Reachable x) : interpret A x.2 = x.1 := by
  obtain ⟨d, rfl⟩ := (A.record.reachable_iff x).mp h
  rw [interpret_record]

/-! ## Forgery: a leaked constructor is an unrecorded axiom -/

/-- An algebra with one more operation, `leaked`, making a theorem of every judgment `j` with
`X j`: an algebra of the extension by the axioms `X`. -/
def leak (A : Algebra.{u, v} S) {X : S.Judgment → Type u} (leaked : ∀ j, X j → A.Carrier j) :
    Algebra.{u, v} (S.axioms X).signature :=
  (S.axioms X).extendAlgebra A fun x _ => leaked _ x

/-- **Forgery**: through the leaked operation clients reach a theorem of every axiom. -/
theorem forge {X : S.Judgment → Type u} (A : Algebra.{u, v} (S.axioms X).signature)
    {j : S.Judgment} (x : X j) : ∃ t : A.Carrier j, A.Reachable t :=
  A.exists_reachable (Signature.provable_axiom x)

/-- **The barrier is needed**: a leaked axiom the signature does not prove gives clients a
theorem whose conclusion the signature does not prove. -/
theorem leak_unsound {X : S.Judgment → Type u} (A : Algebra.{u, v} (S.axioms X).signature)
    {j : S.Judgment} (x : X j) (unprovable : ¬ S.Provable j) :
    ∃ t : A.Carrier j, A.Reachable t ∧ ¬ S.Provable j := by
  obtain ⟨t, ht⟩ := forge A x
  exact ⟨t, ht, unprovable⟩

/-- What clients reach through a leak is exactly what the signature proves with the leaked
judgments as axioms. -/
theorem leak_reachable_iff {X : S.Judgment → Type u} (A : Algebra.{u, v} (S.axioms X).signature)
    (j : S.Judgment) : (∃ t : A.Carrier j, A.Reachable t) ↔ (S.axioms X).signature.Provable j :=
  A.exists_reachable_iff j

/-- An exposed constructor `mk_thm : (j : J) → thm` reaches every judgment. -/
theorem mkThm_reaches (A : Algebra.{u, v} S) (mkThm : ∀ j, A.Carrier j) (j : S.Judgment) :
    ∃ t : (A.leak (X := fun _ => PUnit) fun j _ => mkThm j).Carrier j,
      (A.leak (X := fun _ => PUnit) fun j _ => mkThm j).Reachable t :=
  forge _ PUnit.unit

end Algebra

/-! ## Clients: soundness by instantiation, recording by naturality -/

/-- A **client** of the algebra interface at `j`: it produces a theorem of `j` from any algebra,
using the algebra only through its rule operations. -/
def Client (S : Signature.{u}) (j : S.Judgment) : Type (u + 1) :=
  ∀ A : Algebra.{u, u} S, A.Carrier j

namespace Client

variable {j : S.Judgment}

/-- **Soundness by instantiation**: run at the truncation, a client proves its judgment. No
parametricity is used. -/
theorem sound (c : Client S j) : S.Provable j :=
  (c (Algebra.truncation S)).down.down

/-- **Recording by instantiation**: run at the generated algebra, a client yields a
derivation. -/
def proof (c : Client S j) : Derivation S j := c (generated S)

/-- A client is **natural** when what it computes at every algebra is the interpretation of its
recorded derivation: the recorded derivation is what it did. -/
def Natural (c : Client S j) : Prop := ∀ A, c A = interpret A c.proof

/-- The client given by a derivation. -/
def ofDerivation (d : Derivation S j) : Client S j := fun A => interpret A d

theorem proof_ofDerivation (d : Derivation S j) : (ofDerivation d).proof = d :=
  interpret_generated d

theorem natural_ofDerivation (d : Derivation S j) : (ofDerivation d).Natural := by
  intro A
  rw [proof_ofDerivation]
  rfl

/-- **The natural clients are exactly the derivations.** -/
theorem natural_iff (c : Client S j) : c.Natural ↔ ∃ d, c = ofDerivation d :=
  ⟨fun h => ⟨c.proof, funext fun A => h A⟩,
    fun ⟨d, hd⟩ => hd ▸ natural_ofDerivation d⟩

/-- A natural client run at the recording algebra returns its theorem together with its proof. -/
theorem natural_record {c : Client S j} (h : c.Natural) (A : Algebra.{u, u} S) :
    c A.record = (c A, c.proof) := by
  rw [h A.record, h A, interpret_record]

end Client

end Mettapedia.TypeTheory.JudgmentDerivation

namespace Mettapedia.Logic.TierZero.Certification

open Mettapedia.TypeTheory Mettapedia.TypeTheory.JudgmentDerivation

universe u

/-! ## The shared theorem type of `Logic.DerivationGraph` -/

open Mettapedia.Logic.DerivationGraph in
/-- **`CheckedJudgment` realises the truncation**: a checked judgment exists at `j` exactly when
`j` is provable in the signature of its rules. -/
theorem checkedJudgment_iff {J : Type u} (rules : List J → J → Prop) (j : J) :
    (∃ t : CheckedJudgment rules, t.judgment = j) ↔ (ofRules rules).signature.Provable j := by
  rw [← derives_iff]
  constructor
  · rintro ⟨t, rfl⟩
    exact t.valid
  · intro h
    exact ⟨CheckedJudgment.ofDerivation j h, CheckedJudgment.judgment_ofDerivation j h⟩

/-! ## Controls -/

namespace Controls

/-- One judgment and two premise-free rules concluding it. -/
def two : Signature.{0} where
  Judgment := Unit
  Rule _ := Bool
  Premise _ := Empty
  hypothesis _ e := e.elim

/-- The algebra reading a derivation as the last rule it used. -/
def lastRule : Algebra.{0, 0} two where
  Carrier _ := Bool
  conclude r _ := r

theorem derivation_eq (d : JudgmentDerivation.Derivation two ()) :
    d = .node (interpret lastRule d) fun e => e.elim :=
  match d with
  | .node r _ => congrArg (JudgmentDerivation.Derivation.node r) (funext fun e => e.elim)

theorem lastRule_injective : Function.Injective (interpret lastRule (judgment := ())) := by
  intro d d' same
  rw [derivation_eq d, derivation_eq d', same]

/-- There are exactly two derivations, so none is equivalent to three values. -/
theorem not_equiv_fin_three : ¬ Nonempty (JudgmentDerivation.Derivation two () ≃ Fin 3) := by
  rintro ⟨e⟩
  let f : Fin 3 → Bool := fun i => interpret lastRule (e.symm i)
  have injective : Function.Injective f := lastRule_injective.comp e.symm.injective
  have := Fintype.card_le_of_injective f injective
  simp at this

/-- An algebra with three theorem values that tells the two rules apart. -/
def three : Algebra.{0, 0} two where
  Carrier _ := Fin 3
  conclude r _ := cond (show Bool from r) 0 1

open Classical in
/-- A client that looks at the carrier it is given: Lean's classical logic allows it. -/
noncomputable def peek : Client two () := fun A =>
  if Nonempty (A.Carrier () ≃ Fin 3) then A.conclude (judgment := ()) false fun e => e.elim
  else A.conclude (judgment := ()) true fun e => e.elim

theorem peek_proof : peek.proof = .node (S := two) (judgment := ()) true fun e => e.elim := by
  unfold Client.proof peek
  split
  · rename_i h
    exact absurd h not_equiv_fin_three
  · rfl

/-- **A client that is not natural**: what it records is not what it does at another algebra.
It is still sound (`Client.sound`). -/
theorem peek_not_natural : ¬ peek.Natural := by
  intro natural
  have h := natural three
  rw [peek_proof] at h
  have lhs : peek three = (1 : Fin 3) := by
    unfold peek
    split
    · rfl
    · rename_i h
      exact absurd ⟨Equiv.refl _⟩ h
  have rhs : interpret three (.node (S := two) (judgment := ()) true fun e => e.elim) =
      (0 : Fin 3) := rfl
  have : (1 : Fin 3) = 0 := lhs.symm.trans (h.trans rhs)
  exact absurd this (by decide)

/-- The truncation identifies the two derivations, so it has no homomorphism to the generated
algebra. -/
theorem truncation_forgets :
    IsEmpty (Hom (Algebra.truncation two : Algebra.{0, 0} two) (generated two)) :=
  Algebra.truncation_no_hom_to_generated
    (d := .node (S := two) (judgment := ()) true fun e => e.elim)
    (d' := .node (S := two) (judgment := ()) false fun e => e.elim)
    fun h => Bool.noConfusion (JudgmentDerivation.Derivation.node.inj h).1

/-- A signature with no rules proves nothing, and an algebra with an exposed constructor reaches
the judgment anyway. -/
def empty : Signature.{0} where
  Judgment := Unit
  Rule _ := Empty
  Premise _ := Empty
  hypothesis _ e := e.elim

theorem empty_unprovable : ¬ empty.Provable () :=
  Signature.not_provable_of_isEmpty empty (inferInstanceAs (IsEmpty Empty))

/-- The algebra of booleans, sound for `empty` only because nothing builds its values. -/
def boolAlgebra : Algebra.{0, 0} empty where
  Carrier _ := Bool
  conclude r _ := r.elim

theorem exposed_constructor_forges :
    ∃ t : (boolAlgebra.leak (X := fun _ => PUnit) fun _ _ => true).Carrier (),
      (boolAlgebra.leak (X := fun _ => PUnit) fun _ _ => true).Reachable t ∧
        ¬ empty.Provable () :=
  Algebra.leak_unsound _ PUnit.unit empty_unprovable

/-- Without the leak, no theorem of `boolAlgebra` is reachable. -/
theorem boolAlgebra_sealed (t : boolAlgebra.Carrier ()) : ¬ boolAlgebra.Reachable t :=
  fun h => empty_unprovable h.provable

end Controls

end Mettapedia.Logic.TierZero.Certification
