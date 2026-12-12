module

public import Mettapedia.Logic.TierZero.Certification.LCF
public import Mettapedia.GSLT.LanguageDef.KernelAuthority

/-!
# De Bruijn checkers: membership in the generated derivations, decided on untrusted artifacts

A **de Bruijn checker** for a judgment signature is an executable checker of the tree
(`KernelAuthority.Checker`): a judgment and an untrusted certificate go in, a Boolean comes out.
Its soundness for provability quantifies over every certificate (`Checker.Sound`), where LCF
soundness quantifies over reachable theorems: the recheck is independent of history. Soundness
with certificate completeness is exact authority (`Checker.Authority`). The signature may have
premise positions of any type.

## Results

* **The two styles accept the same judgments** (`lcf_iff_deBruijn`): for every rule algebra and
  every checker with exact authority for the provability of any signature, a judgment is the
  conclusion of a reachable theorem exactly when some certificate of it is accepted.
* **Finite trees are an instance.** The checker of the finite certificate trees of a finite
  presentation has exact authority (`finiteTreeChecker`, `finiteTreeChecker_authority`).
* **The witnessed-tree checker decides membership in the generated derivations.** A certificate
  of `Logic.Derivation` is a tree of witnessed rule applications, with nothing guaranteeing that
  the children match; `Logic.Derivation.valid` tests every node with the local test of a decidable
  rule interface (`RuleWitness`). The valid certificates are exactly the derivations of the
  witness presentation `ofWitness I` (`validEquiv`): reading a valid certificate at the judgment
  it claims (`toDerivation`) and writing a derivation (`writer`, the algebra whose theorem values
  are certificates) are inverse. A certificate is valid exactly when the writer can reach it
  (`writer_reachable_iff`), that is, when it lies in the image of the generated algebra
  (`valid_iff_mem_range`). Soundness and completeness need nothing of the producer
  (`valid_provable`, `exists_valid`, `treeChecker_authority`), and the LCF coincidence holds for
  this checker (`lcf_iff_valid`).
* **The de Bruijn check is the LCF kernel run on the certificate.** Replaying a certificate
  through the shared LCF theorem type `CheckedJudgment` (each node by its checked inference)
  succeeds exactly when the certificate is valid, and yields the theorem of its conclusion
  (`replay_eq`). The two styles share one local check.
* **Every LCF kernel elaborates to the de Bruijn criterion.** A theorem reachable in the recording
  algebra of any algebra of the witness presentation carries a certificate that the checker
  accepts, claiming its conclusion, whose reading interprets to the theorem
  (`record_elaborates`). This is HOL Light's route to OpenTheory: the kernel logs its inferences,
  and an independent reader checks the article.
* **The trusted base of a de Bruijn checker is its local test and its walk.** The same walk with a
  local test that accepts everything accepts every certificate (`checkWith_accepts`).

Controls (`Controls`): the rules `⊢ 0` and `n ⊢ n + 2` with a decidable interface; a certificate
of `2` is accepted, a forged certificate claiming `1` is refused, `1` is not derivable, and the
walk with the permissive test accepts the forgery. The finite tree of `2` over the witness
presentation is accepted, and a tree whose child concludes `2` where `0` is asked is refused.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.DeBruijn

open Mettapedia.TypeTheory Mettapedia.TypeTheory.JudgmentDerivation Mettapedia.OSLF.NativeTypes
open Mettapedia.Logic (RuleWitness Derives)
open Mettapedia.Logic.DerivationGraph (CheckedJudgment)
open Mettapedia.GSLT.LanguageDef.KernelAuthority (Checker)

universe u v w

/-- Certificates: untrusted trees of witnessed rule applications. -/
abbrev Certificate (J : Type u) (W : Type v) := Mettapedia.Logic.Derivation J W

theorem valid_node_iff {J : Type u} {rules : List J → J → Prop} (I : RuleWitness.{u, v} rules)
    (c : J) (w : I.W) (n : ℕ) (ch : Fin n → Certificate J I.W) :
    (Mettapedia.Logic.Derivation.node c w n ch).valid I = true ↔
      I.isInstance w (List.ofFn fun i => (ch i).concl) c = true ∧
        ∀ i, (ch i).valid I = true := by
  simp [Mettapedia.Logic.Derivation.valid, List.all_eq_true]

/-! ## The two styles -/

/-- **The two styles accept the same judgments**: for every algebra and every checker with exact
authority for provability, a judgment is the conclusion of a reachable theorem exactly when some
certificate of it is accepted. -/
theorem lcf_iff_deBruijn {S : Signature.{u}} {Cert : Type w} {C : Checker S.Judgment Cert}
    (authority : C.Authority S.Provable) (A : Algebra.{u, v} S) (j : S.Judgment) :
    (∃ t : A.Carrier j, A.Reachable t) ↔ ∃ x, C.check j x = true :=
  (A.exists_reachable_iff j).trans (authority.meaning_iff_exists_certificate j)

/-! ## Finite certificate trees -/

section FiniteTree

variable (P : Certificates.Presentation.{u}) [DecidableEq P.Judgment]

/-- The checker of the finite certificate trees of a finite presentation. -/
def finiteTreeChecker : Checker P.Judgment (Certificates.Tree P) where
  check j tree := tree.check j

theorem finiteTreeChecker_authority : (finiteTreeChecker P).Authority P.signature.Provable where
  sound j tree accepted := Certificates.Tree.check_sound tree j accepted
  complete j provable := (Certificates.Tree.check_complete (P := P) j).mp provable

end FiniteTree

/-! ## Valid certificates are the derivations of the witness presentation -/

section Witness

variable {J : Type u} {rules : List J → J → Prop} (I : RuleWitness.{u, u} rules)

/-- Read a valid certificate as a derivation of the witness presentation, at the judgment it
claims. -/
def toDerivation : (x : Certificate J I.W) → x.valid I = true → (j : J) → x.concl = j →
    (ofWitness I).Derivation j
  | .node c w n ch, h, _, claims =>
      .node ⟨⟨(w, List.ofFn fun i => (ch i).concl, c), ((valid_node_iff I c w n ch).mp h).1⟩,
          claims⟩ fun p =>
        toDerivation (ch (Fin.cast List.length_ofFn p.down))
          (((valid_node_iff I c w n ch).mp h).2 _) _
          (List.get_ofFn (fun i => (ch i).concl) p.down).symm

/-- **The certificate writer**: the algebra whose theorem values are certificates; a rule
operation writes one node. -/
def writer : Algebra.{u, u} (ofWitness I).signature where
  Carrier _ := Certificate J I.W
  conclude {j} r args := .node j r.1.1.1 r.1.1.2.1.length fun i => args ⟨i⟩

theorem writer_interpret_concl {j : J} (d : (ofWitness I).Derivation j) :
    (interpret (writer I) d).concl = j :=
  match d with
  | .node _ _ => rfl

theorem writer_interpret_valid {j : J} (d : (ofWitness I).Derivation j) :
    (interpret (writer I) d).valid I = true := by
  refine JudgmentDerivation.Derivation.rec
    (motive := fun _ d => (interpret (writer I) d).valid I = true) ?_ d
  intro _ r premises ih
  obtain ⟨⟨⟨w, ps, c⟩, accepted⟩, rfl⟩ := r
  refine (valid_node_iff I _ w _ _).mpr ⟨?_, fun i => ih ⟨i⟩⟩
  have same : (List.ofFn fun i => (interpret (writer I) (premises ⟨i⟩)).concl) = ps :=
    (congrArg List.ofFn (funext fun i => writer_interpret_concl I (premises ⟨i⟩))).trans
      (List.ofFn_get ps)
  exact (congrArg (fun l => I.isInstance w l c) same).trans accepted

/-- Reindexing the children of a certificate node along an equality of arities. -/
theorem node_cast {W : Type v} {c : J} {w : W} {m n : ℕ} (h : m = n)
    (ch : Fin n → Certificate J W) :
    (Mettapedia.Logic.Derivation.node c w m fun i => ch (Fin.cast h i)) = .node c w n ch := by
  subst h
  rfl

/-- Writing a read certificate gives it back. -/
theorem writer_interpret_toDerivation : ∀ (x : Certificate J I.W) (h : x.valid I = true)
    (j : J) (claims : x.concl = j), interpret (writer I) (toDerivation I x h j claims) = x
  | .node c w n ch, h, j, claims => by
      subst claims
      refine Eq.trans ?_ (node_cast (List.length_ofFn (f := fun i => (ch i).concl)) ch)
      exact congrArg (Mettapedia.Logic.Derivation.node c w _)
        (funext fun i => writer_interpret_toDerivation (ch (Fin.cast List.length_ofFn i)) _ _ _)

/-- Reading a certificate at two equal judgments gives the same derivation. -/
theorem toDerivation_heq (x : Certificate J I.W) (h : x.valid I = true) {j j' : J}
    (claims : x.concl = j) (claims' : x.concl = j') :
    HEq (toDerivation I x h j claims) (toDerivation I x h j' claims') := by
  subst claims claims'
  rfl

/-- Two derivations of the witness presentation with one witness and one conclusion are equal
when their premise lists are equal and their premise derivations correspond. -/
theorem node_congr {j : J} {w : I.W} {c : J} {ps qs : List J} (same : qs = ps)
    {accepted : I.isInstance w ps c = true} {accepted' : I.isInstance w qs c = true}
    {claims : c = j}
    {premises : (p : ULift (Fin ps.length)) → (ofWitness I).Derivation (ps.get p.down)}
    {premises' : (p : ULift (Fin qs.length)) → (ofWitness I).Derivation (qs.get p.down)}
    (children : ∀ p, HEq (premises' p)
      (premises ⟨Fin.cast (congrArg List.length same) p.down⟩)) :
    (.node ⟨⟨(w, qs, c), accepted'⟩, claims⟩ premises' : (ofWitness I).Derivation j) =
      .node ⟨⟨(w, ps, c), accepted⟩, claims⟩ premises := by
  subst same
  exact congrArg (JudgmentDerivation.Derivation.node _) (funext fun p => eq_of_heq (children p))

/-- Reading back a certificate written from a derivation recovers that derivation. -/
theorem toDerivation_of_writer {j : J} (d : (ofWitness I).Derivation j) :
    ∀ (x : Certificate J I.W) (h : x.valid I = true) (claims : x.concl = j),
      interpret (writer I) d = x → toDerivation I x h j claims = d := by
  refine JudgmentDerivation.Derivation.rec (motive := fun k d => ∀ (x : Certificate J I.W)
    (h : x.valid I = true) (claims : x.concl = k), interpret (writer I) d = x →
      toDerivation I x h k claims = d) ?_ d
  intro k r premises ih x h claims written
  obtain ⟨⟨⟨w, ps, c⟩, accepted⟩, hc⟩ := r
  cases x with
  | node c' w' n' ch' =>
      obtain ⟨rfl, rfl, rfl, children⟩ := Mettapedia.Logic.Derivation.node.inj written
      obtain rfl := eq_of_heq children
      subst hc
      refine node_congr I ((congrArg List.ofFn
        (funext fun i => writer_interpret_concl I (premises ⟨i⟩))).trans
          (List.ofFn_get ps)) fun p => ?_
      have back := ih ⟨Fin.cast List.length_ofFn p.down⟩ _
        (((valid_node_iff I _ _ _ _).mp h).2 _) (writer_interpret_concl I _) rfl
      exact (toDerivation_heq I _ _ _ _).trans (heq_of_eq back)

/-- **Reading a written derivation gives it back.** -/
theorem toDerivation_writer {j : J} (d : (ofWitness I).Derivation j)
    (h : (interpret (writer I) d).valid I = true) :
    toDerivation I (interpret (writer I) d) h j (writer_interpret_concl I d) = d :=
  toDerivation_of_writer I d _ h _ rfl

/-- **Valid certificates are the derivations of the witness presentation.** -/
def validEquiv : {x : Certificate J I.W // x.valid I = true} ≃
    Σ j, (ofWitness I).Derivation j where
  toFun x := ⟨x.1.concl, toDerivation I x.1 x.2 _ rfl⟩
  invFun p := ⟨interpret (writer I) p.2, writer_interpret_valid I p.2⟩
  left_inv x := Subtype.ext (writer_interpret_toDerivation I x.1 x.2 _ rfl)
  right_inv p := Sigma.ext (writer_interpret_concl I p.2)
    ((toDerivation_heq I _ _ _ (writer_interpret_concl I p.2)).trans
      (heq_of_eq (toDerivation_writer I p.2 _)))

theorem validEquiv_concl (x : {x : Certificate J I.W // x.valid I = true}) :
    (validEquiv I x).1 = x.1.concl :=
  rfl

/-- **A certificate is valid exactly when it lies in the image of the generated algebra.** -/
theorem valid_iff_mem_range (x : Certificate J I.W) :
    x.valid I = true ↔ ∃ p : Σ j, (ofWitness I).Derivation j, interpret (writer I) p.2 = x :=
  ⟨fun h => ⟨⟨x.concl, toDerivation I x h _ rfl⟩,
      writer_interpret_toDerivation I x h _ rfl⟩,
    fun ⟨p, hp⟩ => hp ▸ writer_interpret_valid I p.2⟩

/-- **The checker decides reachability in the certificate writer.** -/
theorem writer_reachable_iff {j : J} (x : Certificate J I.W) :
    (writer I).Reachable (j := j) x ↔ x.valid I = true ∧ x.concl = j := by
  refine ((writer I).reachable_iff (j := j) x).trans ?_
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨writer_interpret_valid I d, writer_interpret_concl I d⟩
  · rintro ⟨h, claims⟩
    exact ⟨toDerivation I x h j claims, writer_interpret_toDerivation I x h j claims⟩

/-- **Soundness of the de Bruijn checker**, with no hypothesis on who produced the certificate. -/
theorem valid_provable (x : Certificate J I.W) (h : x.valid I = true) :
    (ofWitness I).signature.Provable x.concl :=
  ⟨toDerivation I x h _ rfl⟩

/-- **Completeness of the de Bruijn checker.** -/
theorem exists_valid {j : J} (h : (ofWitness I).signature.Provable j) :
    ∃ x : Certificate J I.W, x.valid I = true ∧ x.concl = j :=
  h.elim fun d =>
    ⟨interpret (writer I) d, writer_interpret_valid I d, writer_interpret_concl I d⟩

/-- The checker of `Logic.Derivation` as a de Bruijn checker of the witness presentation: a valid
certificate whose conclusion is the judgment. -/
def treeChecker [DecidableEq J] : Checker J (Certificate J I.W) where
  check j x := x.valid I && decide (x.concl = j)

theorem treeChecker_authority [DecidableEq J] :
    (treeChecker I).Authority (ofWitness I).signature.Provable where
  sound j x accepted := by
    simp only [treeChecker, Bool.and_eq_true, decide_eq_true_eq] at accepted
    exact accepted.2 ▸ valid_provable I x accepted.1
  complete j provable := by
    obtain ⟨x, valid, claims⟩ := exists_valid I provable
    exact ⟨x, by simp [treeChecker, valid, claims]⟩

/-- For every algebra of the witness presentation, a judgment is the conclusion of a reachable
theorem exactly when some valid certificate claims it. -/
theorem lcf_iff_valid (A : Algebra.{u, v} (ofWitness I).signature) (j : J) :
    (∃ t : A.Carrier j, A.Reachable t) ↔
      ∃ x : Certificate J I.W, x.valid I = true ∧ x.concl = j :=
  (A.exists_reachable_iff j).trans
    ⟨fun provable => exists_valid I provable, fun ⟨x, valid, claims⟩ => claims ▸ valid_provable I x valid⟩

/-! ## Every LCF kernel elaborates to the de Bruijn criterion -/

/-- **Elaboration to the de Bruijn criterion**: a theorem reachable in the recording algebra of
any algebra of the witness presentation comes with a certificate the checker accepts, claiming its
conclusion, whose reading interprets to the theorem. -/
theorem record_elaborates (A : Algebra.{u, v} (ofWitness I).signature) {j : J}
    {x : A.record.Carrier j} (h : A.record.Reachable x) :
    ∃ (cert : Certificate J I.W) (valid : cert.valid I = true) (claims : cert.concl = j),
      interpret A (toDerivation I cert valid j claims) = x.1 := by
  refine ⟨interpret (writer I) x.2, writer_interpret_valid I x.2,
    writer_interpret_concl I x.2, ?_⟩
  rw [toDerivation_writer]
  exact Algebra.record_faithful A h

end Witness

/-! ## The de Bruijn check is the LCF kernel run on the certificate -/

section Replay

variable {J : Type u} {rules : List J → J → Prop} (I : RuleWitness.{u, v} rules)

/-- Every entry present, or nothing. -/
def allSome {α : Type w} : List (Option α) → Option (List α)
  | [] => some []
  | x :: xs => x.bind fun y => (allSome xs).map (y :: ·)

theorem allSome_map_some {α : Type w} : ∀ l : List α, allSome (l.map some) = some l
  | [] => rfl
  | y :: ys => by simp [allSome, allSome_map_some ys]

theorem allSome_eq_none {α : Type w} : ∀ {l : List (Option α)}, none ∈ l → allSome l = none
  | [], h => absurd h List.not_mem_nil
  | x :: xs, h => by
      rcases List.mem_cons.mp h with rfl | tail
      · rfl
      · cases x <;> simp [allSome, allSome_eq_none tail]

/-- Replay a certificate through the shared LCF kernel: rebuild every node by the kernel's checked
inference, `CheckedJudgment.infer`. -/
def replay : Certificate J I.W → Option (CheckedJudgment rules)
  | .node c w _ ch =>
      (allSome (List.ofFn fun i => replay (ch i))).bind fun ts => CheckedJudgment.infer I w ts c

/-- **Replaying a certificate through the LCF kernel is the de Bruijn check**: it succeeds exactly
on valid certificates, with the theorem of their conclusion. -/
theorem replay_eq : ∀ x : Certificate J I.W,
    replay I x = if h : x.valid I = true then
      some (CheckedJudgment.ofDerivation x.concl (Mettapedia.Logic.Derivation.valid_sound I x h))
    else none
  | .node c w n ch => by
      by_cases kids : ∀ i, (ch i).valid I = true
      · have each : ∀ i, replay I (ch i) =
            some (CheckedJudgment.ofDerivation (ch i).concl
              (Mettapedia.Logic.Derivation.valid_sound I (ch i) (kids i))) := by
          intro i
          rw [replay_eq (ch i), dite_eq_left (kids i)]
        have collected : allSome (List.ofFn fun i => replay I (ch i)) =
            some (List.ofFn fun i => CheckedJudgment.ofDerivation (ch i).concl
              (Mettapedia.Logic.Derivation.valid_sound I (ch i) (kids i))) := by
          rw [show (List.ofFn fun i => replay I (ch i)) = (List.ofFn fun i =>
              CheckedJudgment.ofDerivation (ch i).concl
                (Mettapedia.Logic.Derivation.valid_sound I (ch i) (kids i))).map some by
            rw [List.map_ofFn]
            exact congrArg List.ofFn (funext each)]
          exact allSome_map_some _
        have judgments : (List.ofFn fun i => CheckedJudgment.ofDerivation (ch i).concl
              (Mettapedia.Logic.Derivation.valid_sound I (ch i) (kids i))).map
              CheckedJudgment.judgment = List.ofFn fun i => (ch i).concl := by
          rw [List.map_ofFn]
          congr 1
          funext i
          exact CheckedJudgment.judgment_ofDerivation _ _
        change (allSome (List.ofFn fun i => replay I (ch i))).bind
          (fun ts => CheckedJudgment.infer I w ts c) = _
        rw [collected, Option.bind_some]
        unfold CheckedJudgment.infer
        by_cases test : I.isInstance w (List.ofFn fun i => (ch i).concl) c = true
        · have whole : (Mettapedia.Logic.Derivation.node c w n ch).valid I = true :=
            (valid_node_iff I c w n ch).mpr ⟨test, kids⟩
          rw [dite_eq_left (judgments ▸ test), dite_eq_left whole]
          rfl
        · have whole : ¬ (Mettapedia.Logic.Derivation.node c w n ch).valid I = true :=
            fun h => test ((valid_node_iff I c w n ch).mp h).1
          rw [dite_eq_right (judgments ▸ test), dite_eq_right whole]
      · obtain ⟨i, bad⟩ := not_forall.mp kids
        have none_i : replay I (ch i) = none := by
          rw [replay_eq (ch i), dite_eq_right bad]
        have whole : ¬ (Mettapedia.Logic.Derivation.node c w n ch).valid I = true :=
          fun h => bad (((valid_node_iff I c w n ch).mp h).2 i)
        change (allSome (List.ofFn fun i => replay I (ch i))).bind
          (fun ts => CheckedJudgment.infer I w ts c) = _
        rw [allSome_eq_none (List.mem_ofFn.mpr ⟨i, none_i⟩), dite_eq_right whole]
        rfl

end Replay

/-! ## The trusted base of a de Bruijn checker -/

section TrustedBase

variable {J : Type u} {rules : List J → J → Prop} (I : RuleWitness.{u, v} rules)

/-- The checker's walk with an arbitrary local test. -/
def checkWith {W : Type v} (test : W → List J → J → Bool) : Certificate J W → Bool
  | .node c w _ ch =>
      test w (List.ofFn fun i => (ch i).concl) c &&
        (List.ofFn fun i => checkWith test (ch i)).all id

theorem valid_eq_checkWith : ∀ x : Certificate J I.W, x.valid I = checkWith I.isInstance x
  | .node c w n ch => by
      simp only [Mettapedia.Logic.Derivation.valid, checkWith]
      congr 2
      congr 1
      funext i
      exact valid_eq_checkWith (ch i)

/-- **The local test is trusted**: with a test that accepts everything, the walk accepts every
certificate. -/
theorem checkWith_accepts {W : Type v} :
    ∀ x : Certificate J W, checkWith (fun _ _ _ => true) x = true
  | .node c w n ch => by
      simp only [checkWith, Bool.true_and, List.all_eq_true, List.mem_ofFn, id]
      rintro _ ⟨i, rfl⟩
      exact checkWith_accepts (ch i)

end TrustedBase

/-! ## Controls -/

namespace Controls

/-- The rules `⊢ 0` and `n ⊢ n + 2`. -/
def evenRules (ps : List ℕ) (j : ℕ) : Prop :=
  (ps = [] ∧ j = 0) ∨ ∃ n, ps = [n] ∧ j = n + 2

/-- Witness `true` names `⊢ 0`, witness `false` names `n ⊢ n + 2`. -/
def evenTest : Bool → List ℕ → ℕ → Bool
  | true, ps, j => decide (ps = [] ∧ j = 0)
  | false, ps, j => match ps with
    | [n] => decide (j = n + 2)
    | _ => false

/-- The decidable interface of the rules. -/
def evenWitness : RuleWitness.{0, 0} evenRules where
  W := Bool
  isInstance := evenTest
  sound := by
    intro w ps j h
    cases w with
    | true => exact Or.inl (by simpa [evenTest] using h)
    | false =>
        match ps, h with
        | [n], h => exact Or.inr ⟨n, rfl, by simpa [evenTest] using h⟩
  complete := by
    rintro ps j (⟨rfl, rfl⟩ | ⟨n, rfl, rfl⟩)
    · exact ⟨true, by simp [evenTest]⟩
    · exact ⟨false, by simp [evenTest]⟩

/-- A certificate of `2`: `⊢ 0`, then `0 ⊢ 2`. -/
def certTwo : Certificate ℕ Bool :=
  .node 2 false 1 fun _ => .node 0 true 0 Fin.elim0

/-- A forged certificate: it claims `⊢ 1` by the rule `⊢ 0`. -/
def forged : Certificate ℕ Bool := .node 1 true 0 Fin.elim0

theorem certTwo_accepted : certTwo.valid evenWitness = true := by decide

theorem forged_refused : forged.valid evenWitness = false := by decide

/-- `1` is not derivable: every derivable number is even. -/
theorem one_underivable : ¬ Derives evenRules 1 := by
  intro h
  have even : ∀ {j}, Derives evenRules j → j % 2 = 0 := by
    intro j d
    refine Derives.least (fun j => j % 2 = 0) ?_ d
    rintro ps k (⟨rfl, rfl⟩ | ⟨n, rfl, rfl⟩) ih
    · rfl
    · have := ih n (by simp)
      omega
  exact absurd (even h) (by decide)

/-- So no certificate of `1` is accepted, whoever wrote it. -/
theorem no_certificate_of_one (x : Certificate ℕ evenWitness.W) (claims : x.concl = 1) :
    x.valid evenWitness = false := by
  by_contra accepted
  have := Mettapedia.Logic.Derivation.valid_sound evenWitness x (by simpa using accepted)
  rw [claims] at this
  exact one_underivable this

/-- The permissive local test accepts the forgery. -/
theorem permissive_accepts_forged : checkWith (fun (_ : Bool) _ _ => true) forged = true :=
  checkWith_accepts forged

instance : DecidableEq (ofWitness evenWitness).Judgment := inferInstanceAs (DecidableEq ℕ)

/-- The finite tree of `2` over the witness presentation: `⊢ 0`, then `0 ⊢ 2`. -/
def treeTwo : Certificates.Tree (ofWitness evenWitness) :=
  .node ⟨(false, [0], 2), rfl⟩ fun _ => .node ⟨(true, [], 0), rfl⟩ Fin.elim0

/-- A finite tree whose rule `0 ⊢ 2` has a child concluding `2`. -/
def treeMismatch : Certificates.Tree (ofWitness evenWitness) :=
  .node ⟨(false, [0], 2), rfl⟩ fun _ => treeTwo

theorem treeTwo_accepted :
    (finiteTreeChecker (ofWitness evenWitness)).check (2 : ℕ) treeTwo = true := by decide

theorem treeMismatch_refused :
    (finiteTreeChecker (ofWitness evenWitness)).check (2 : ℕ) treeMismatch = false := by decide

end Controls

end Mettapedia.Logic.TierZero.Certification.DeBruijn
