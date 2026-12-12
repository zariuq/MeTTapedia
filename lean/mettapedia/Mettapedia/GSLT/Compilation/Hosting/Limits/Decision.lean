module

public import Mettapedia.GSLT.Core.ComputabilityClasses
public import Mettapedia.GSLT.Compilation.Hosting.Measures

/-!
# A computable weak hosting decides its source

Let `C` be a weak correspondence (`Representation.Hosting.WeakCorrespondence`) from `source` to `target`, both with
coded terms. Suppose:

* a function computable on codes lists the successors of every target state related to a source state (so the
  target is finitely branching there);
* a function computable on codes gives every source term a related state (`host`);
* `related` and `shows` are decidable on codes, and `potential` is computable on codes.

Then the one-step relation of the source is decidable on codes (`decidable_of_weak`; with computable successor lists
of the whole target, `decidableSteps_of_weak`).

**The search.** From `host a`, a step is silent for `a` when it lands on a state related to `a` with a lower
potential; the tests of `related` and `potential` find the silent steps. The potential falls along every silent step,
so a silent path from `host a` has at most `potential a (host a)` steps, and the states it reaches are the members of
a finite list computed from the code of `a` (`layers`, `mem_layers_of_reached`). Then `a` steps to `b` exactly when
some step out of a state of that list is not silent and lands on a state that shows `b`:

* such a step is observed (`readStep`), so it is a source step from `a` to the one source state the state shows
  (`shows_unique`);
* every source step from `a` is a silent path followed by one more step from every state related to `a`
  (`forward`); if that step is silent too, the same holds at its end, whose potential is lower, so some step that is
  not silent ends at a state that shows `b` (`observed_step`).

**Strict correspondences** (`decidable_of_strict`, `decidableSteps_of_strict`). When the potential is zero on
related pairs (`Hosting.Strict`), no step from a related state is silent, so the successors of `a` are the source
states shown by the successors of `host a`. Neither `related` nor `potential` needs to be computable, and only the
successors of the states `host a` are listed.

Each hypothesis is needed: for each, a weak correspondence meets the others and its source has a one-step relation
that is not decidable (`Hosting.Limits.Controls`).
-/


@[expose] public section

set_option autoImplicit false

universe uS uT

namespace Mettapedia.GSLT.Compilation.Hosting.Limits

open Mettapedia.Computability
open Mettapedia.GSLT
open Mettapedia.GSLT.ComputabilityClasses
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence SilentStep)

/-! ## A search in layers -/

section Layers

variable {V : Type*}

/-- **The states within `k` steps** of `start` along `next`, as a list: each layer adds the successors of the
states found so far. -/
def layers (next : V → List V) (start : V) (k : ℕ) : List V :=
  (fun found => found ++ found.flatMap next)^[k] [start]

theorem layers_zero (next : V → List V) (start : V) : layers next start 0 = [start] := rfl

theorem layers_succ (next : V → List V) (start : V) (k : ℕ) :
    layers next start (k + 1) = layers next start k ++ (layers next start k).flatMap next :=
  Function.iterate_succ_apply' _ _ _

theorem mem_layers_succ {next : V → List V} {start v : V} {k : ℕ} :
    v ∈ layers next start (k + 1) ↔ v ∈ layers next start k ∨ ∃ u ∈ layers next start k, v ∈ next u := by
  rw [layers_succ, List.mem_append, List.mem_flatMap]

theorem layers_mono {next : V → List V} {start v : V} {j k : ℕ} (le : j ≤ k)
    (member : v ∈ layers next start j) : v ∈ layers next start k := by
  induction k with
  | zero =>
      obtain rfl := Nat.le_zero.mp le
      exact member
  | succ k ih =>
      rcases Nat.of_le_succ le with le | rfl
      · exact mem_layers_succ.mpr (Or.inl (ih le))
      · exact member

/-- A state of a layer is reached from `start` along `next`. -/
theorem reached_of_mem_layers {next : V → List V} {start : V} :
    ∀ {k : ℕ} {v : V}, v ∈ layers next start k → Relation.ReflTransGen (fun u w => w ∈ next u) start v
  | 0, v, member => by
      rw [layers_zero, List.mem_singleton] at member
      subst member
      exact .refl
  | k + 1, _, member => by
      rcases mem_layers_succ.mp member with earlier | ⟨u, inside, step⟩
      · exact reached_of_mem_layers earlier
      · exact (reached_of_mem_layers inside).tail step

/-- **Along a measure that falls at every step of `next`, every state reached from `start` is in the layer of the
measure of `start`.** -/
theorem mem_layers_of_reached {next : V → List V} {start v : V} (measure : V → ℕ)
    (falls : ∀ u w, w ∈ next u → measure w < measure u)
    (reached : Relation.ReflTransGen (fun u w => w ∈ next u) start v) :
    v ∈ layers next start (measure start) := by
  have bounded : measure v ≤ measure start ∧ v ∈ layers next start (measure start - measure v) := by
    induction reached with
    | refl => exact ⟨le_rfl, by rw [Nat.sub_self, layers_zero]; exact List.mem_singleton_self _⟩
    | @tail u w _ step ih =>
        obtain ⟨le, member⟩ := ih
        have lower := falls u w step
        exact ⟨by omega, layers_mono (j := measure start - measure u + 1) (by omega)
          (mem_layers_succ.mpr (Or.inr ⟨u, member, step⟩))⟩
  exact layers_mono (Nat.sub_le _ _) bounded.2

/-- The layers are computable on codes when the successors, the start and the number of layers are. -/
theorem layers_codeComputable {α : Type*} [Coded α] [Coded V] {next : α → V → List V} {start : α → V}
    {count : α → ℕ} (hNext : CodeComputable₂ next) (hStart : CodeComputable start)
    (hCount : CodeComputable count) :
    CodeComputable fun argument => layers (next argument) (start argument) (count argument) := by
  have hStep : CodeComputable₂ fun (argument : α) (found : List V) => found ++ found.flatMap (next argument) :=
    CodeComputable.list_append CodeComputable.snd
      (CodeComputable.list_flatMap (image := fun (p : α × List V) (v : V) => next p.1 v) CodeComputable.snd
        (hNext.comp ((CodeComputable.fst.comp CodeComputable.fst).pair CodeComputable.snd)))
  exact (CodeComputable.iterate hCount (CodeComputable.list_cons hStart CodeComputable.list_nil) hStep).of_eq
    fun _ => rfl

end Layers

/-! ## Tests on codes and functions computable on codes -/

section Codes

variable {α β : Type} [Coded α] [Coded β]

/-- A computable test on pairs of numbers, read at the codes of two values, is computable on codes. -/
theorem test_codeComputable {test : ℕ × ℕ → Bool} (computable : Computable test) :
    CodeComputable₂ fun (a : α) (b : β) => test (code a, code b) := by
  refine ⟨fun n => cond (test n.unpair) 1 0,
    Computable.cond (computable.comp Primrec.unpair.to_comp) (Computable.const 1) (Computable.const 0),
    fun pair => ?_⟩
  simp only [code_pair, Nat.unpair_pair]
  cases test (code pair.1, code pair.2) <;> rfl

/-- **A Boolean function computable on codes decides the relation it agrees with.** -/
theorem decidableOnCodes_of_codeComputable {R : α → β → Prop} {f : α → β → Bool}
    (computable : CodeComputable₂ f) (agrees : ∀ a b, f a b = true ↔ R a b) : DecidableOnCodes R := by
  obtain ⟨track, trackComputable, tracks⟩ := computable
  refine ⟨fun p => decide (track (Nat.pair p.1 p.2) = 1),
    Primrec.eq.decide.to_comp.comp
      (trackComputable.comp (Primrec₂.natPair.to_comp.comp Computable.fst Computable.snd)) (Computable.const 1),
    fun a b => ?_⟩
  have tracked : track (Nat.pair (code a) (code b)) = code (f a b) := tracks (a, b)
  show decide (track (Nat.pair (code a) (code b)) = 1) = true ↔ R a b
  rw [← agrees, tracked]
  cases f a b <;> simp

end Codes

section Encodings

variable {γ δ : Type} [Primcodable γ] [Primcodable δ] [Coded γ] [Coded δ]

/-- **A computable function is computable on codes** where the codes are Mathlib's encodings. -/
theorem codeComputable_of_computable (codeLeft : ∀ a : γ, code a = Encodable.encode a)
    (codeRight : ∀ b : δ, code b = Encodable.encode b) {f : γ → δ} (computable : Computable f) :
    CodeComputable f := by
  refine ⟨fun n => ((Encodable.decode n : Option γ).map fun a => Encodable.encode (f a)).getD 0,
    Computable.option_getD (Computable.option_map Computable.decode
      (Computable.encode.comp (computable.comp Computable.snd)).to₂) (Computable.const 0), fun a => ?_⟩
  beta_reduce
  rw [codeLeft, codeRight, Encodable.encodek]
  rfl

/-- **A relation with a computable Boolean test is decidable on codes** where the codes are Mathlib's encodings. -/
theorem decidableOnCodes_of_computable (codeLeft : ∀ a : γ, code a = Encodable.encode a)
    (codeRight : ∀ b : δ, code b = Encodable.encode b) {R : γ → δ → Prop} {test : γ × δ → Bool}
    (computable : Computable test) (agrees : ∀ a b, test (a, b) = true ↔ R a b) : DecidableOnCodes R :=
  (decidableOnCodes_iff codeLeft codeRight R).mpr
    (ComputablePred.computable_iff.mpr ⟨test, computable, funext fun p => propext (agrees p.1 p.2).symm⟩)

end Encodings

/-! ## The decision procedure -/

section Procedure

variable {A T : Type} [Coded A] [Coded T]

/-- **The silent successors of `t` for the source state `a`**: the listed successors that the test of `related`
relates to `a` and whose potential is lower. -/
def silentNext (relatedB : A → T → Bool) (potential : A → T → ℕ) (next : T → List T) (a : A) (t : T) : List T :=
  (next t).filter fun t' => relatedB a t' && decide (potential a t' < potential a t)

/-- **The states reached from `host a` by silent paths**, as a list: as many layers as the potential at `host a`. -/
def silentReach (relatedB : A → T → Bool) (potential : A → T → ℕ) (next : T → List T) (host : A → T) (a : A) :
    List T :=
  layers (silentNext relatedB potential next a) (host a) (potential a (host a))

/-- **The decision of a source step**: some step out of a state reached silently is not silent and lands on a
state that shows `b`. -/
def decideStep (relatedB showsB : A → T → Bool) (potential : A → T → ℕ) (next : T → List T) (host : A → T)
    (a b : A) : Bool :=
  (silentReach relatedB potential next host a).any fun t₁ => (next t₁).any fun t₂ =>
    showsB b t₂ && !(relatedB a t₂ && decide (potential a t₂ < potential a t₁))

/-- **The decision of a source step, for a strict correspondence**: some successor of `host a` shows `b`. -/
def decideStrict (showsB : A → T → Bool) (next : T → List T) (host : A → T) (a b : A) : Bool :=
  (next (host a)).any (showsB b)

variable {relatedB showsB : A → T → Bool} {potential : A → T → ℕ} {next : T → List T} {host : A → T}

theorem silentNext_codeComputable (hRelated : CodeComputable₂ relatedB) (hPotential : CodeComputable₂ potential)
    (hNext : CodeComputable next) : CodeComputable₂ (silentNext relatedB potential next) :=
  CodeComputable.list_filter (hNext.comp CodeComputable.snd)
    (CodeComputable.and
      (hRelated.comp ((CodeComputable.fst.comp CodeComputable.fst).pair CodeComputable.snd))
      (CodeComputable.nat_lt
        (hPotential.comp ((CodeComputable.fst.comp CodeComputable.fst).pair CodeComputable.snd))
        (hPotential.comp ((CodeComputable.fst.comp CodeComputable.fst).pair
          (CodeComputable.snd.comp CodeComputable.fst)))))

theorem silentReach_codeComputable (hRelated : CodeComputable₂ relatedB) (hPotential : CodeComputable₂ potential)
    (hNext : CodeComputable next) (hHost : CodeComputable host) :
    CodeComputable (silentReach relatedB potential next host) :=
  layers_codeComputable (next := silentNext relatedB potential next)
    (silentNext_codeComputable hRelated hPotential hNext) hHost
    (hPotential.comp (CodeComputable.id.pair hHost))

theorem decideStep_codeComputable (hRelated : CodeComputable₂ relatedB) (hShows : CodeComputable₂ showsB)
    (hPotential : CodeComputable₂ potential) (hNext : CodeComputable next) (hHost : CodeComputable host) :
    CodeComputable₂ (decideStep relatedB showsB potential next host) := by
  have inner : CodeComputable₂ fun (q : (A × A) × T) (t₂ : T) =>
      showsB q.1.2 t₂ && !(relatedB q.1.1 t₂ && decide (potential q.1.1 t₂ < potential q.1.1 q.2)) :=
    CodeComputable.and
      (hShows.comp ((CodeComputable.snd.comp (CodeComputable.fst.comp CodeComputable.fst)).pair
        CodeComputable.snd))
      (CodeComputable.not (CodeComputable.and
        (hRelated.comp ((CodeComputable.fst.comp (CodeComputable.fst.comp CodeComputable.fst)).pair
          CodeComputable.snd))
        (CodeComputable.nat_lt
          (hPotential.comp ((CodeComputable.fst.comp (CodeComputable.fst.comp CodeComputable.fst)).pair
            CodeComputable.snd))
          (hPotential.comp ((CodeComputable.fst.comp (CodeComputable.fst.comp CodeComputable.fst)).pair
            (CodeComputable.snd.comp CodeComputable.fst))))))
  have outer : CodeComputable₂ fun (p : A × A) (t₁ : T) => (next t₁).any fun t₂ =>
      showsB p.2 t₂ && !(relatedB p.1 t₂ && decide (potential p.1 t₂ < potential p.1 t₁)) :=
    CodeComputable.list_any (hNext.comp CodeComputable.snd) inner
  exact (CodeComputable.list_any
    ((silentReach_codeComputable hRelated hPotential hNext hHost).comp CodeComputable.fst) outer).of_eq
    fun _ => rfl

theorem decideStrict_codeComputable (hShows : CodeComputable₂ showsB) (hNext : CodeComputable next)
    (hHost : CodeComputable host) : CodeComputable₂ (decideStrict showsB next host) :=
  (CodeComputable.list_any (hNext.comp (hHost.comp CodeComputable.fst))
    (hShows.comp ((CodeComputable.snd.comp CodeComputable.fst).pair CodeComputable.snd))).of_eq fun _ => rfl

end Procedure

/-! ## Correctness -/

section Correctness

variable {source : GSLT.{uS}} {target : GSLT.{uT}} (C : WeakCorrespondence source target)

/-- A silent path from a related state stays related. -/
theorem related_of_silent {a : source.Term} {t v : target.Term} (related : C.related a t)
    (path : Relation.ReflTransGen (SilentStep target C.related C.potential a) t v) : C.related a v := by
  induction path with
  | refl => exact related
  | tail _ step _ => exact step.2.1

/-- The potential does not rise along a silent path. -/
theorem potential_le_of_silent {a : source.Term} {t v : target.Term}
    (path : Relation.ReflTransGen (SilentStep target C.related C.potential a) t v) :
    C.potential a v ≤ C.potential a t := by
  induction path with
  | refl => exact le_rfl
  | tail _ step ih => exact step.2.2.le.trans ih

/-- **Every source step ends with a step that is not silent.** From every state related to `a`, a source step from
`a` to `b` is a silent path followed by a step that is not silent and lands on a state that shows `b`. By induction
on the potential: if the last step given by `forward` is silent, the same holds at its end. -/
theorem observed_step {a b : source.Term} (stepped : source.Step a b) :
    ∀ (bound : ℕ) (t : target.Term), C.potential a t = bound → C.related a t →
      ∃ t₁ t₂, Relation.ReflTransGen (SilentStep target C.related C.potential a) t t₁ ∧ target.Step t₁ t₂ ∧
        C.shows b t₂ ∧ ¬ (C.related a t₂ ∧ C.potential a t₂ < C.potential a t₁) := by
  intro bound
  refine Nat.strong_induction_on bound ?_
  intro bound smaller t atBound related
  obtain ⟨t₁, t₂, path, step, -, shown⟩ := C.forward related stepped
  by_cases silent : C.related a t₂ ∧ C.potential a t₂ < C.potential a t₁
  · have lower : C.potential a t₂ < bound := atBound ▸ silent.2.trans_le (potential_le_of_silent C path)
    obtain ⟨u₁, u₂, path', step', shown', notSilent⟩ := smaller _ lower t₂ rfl silent.1
    exact ⟨u₁, u₂, (path.tail ⟨step, silent⟩).trans path', step', shown', notSilent⟩
  · exact ⟨t₁, t₂, path, step, shown, silent⟩

end Correctness

section Decision

variable {source target : GSLT.{0}} [Coded source.Term] [Coded target.Term]
variable (C : WeakCorrespondence source target)

omit [Coded source.Term] [Coded target.Term] in
/-- **The decision procedure is correct**, for tests that agree with `related` and `shows`, a successor list
exact at related states, and a related state for every source term. -/
theorem decideStep_iff {next : target.Term → List target.Term}
    (lists : ∀ ⦃a : source.Term⦄ ⦃t : target.Term⦄, C.related a t → ∀ t', t' ∈ next t ↔ target.Step t t')
    {host : source.Term → target.Term} (hosted : ∀ a, C.related a (host a))
    {relatedB showsB : source.Term → target.Term → Bool}
    (relatedAgrees : ∀ a t, relatedB a t = true ↔ C.related a t)
    (showsAgrees : ∀ b t, showsB b t = true ↔ C.shows b t) (a b : source.Term) :
    decideStep relatedB showsB C.potential next host a b = true ↔ source.Step a b := by
  have silentTest : ∀ {u w : target.Term}, (relatedB a w && decide (C.potential a w < C.potential a u)) = true ↔
      C.related a w ∧ C.potential a w < C.potential a u := by
    intro u w
    rw [Bool.and_eq_true, decide_eq_true_iff, relatedAgrees]
  have silentPath : ∀ {v : target.Term}, v ∈ silentReach relatedB C.potential next host a →
      Relation.ReflTransGen (SilentStep target C.related C.potential a) (host a) v := by
    intro v member
    have reached := reached_of_mem_layers member
    clear member
    induction reached with
    | refl => exact .refl
    | tail _ step ih =>
        obtain ⟨inNext, test⟩ := List.mem_filter.mp step
        obtain ⟨related', lower⟩ := silentTest.mp test
        exact ih.tail ⟨(lists (related_of_silent C (hosted a) ih) _).mp inNext, related', lower⟩
  have inReach : ∀ {v : target.Term}, Relation.ReflTransGen (SilentStep target C.related C.potential a) (host a) v →
      v ∈ silentReach relatedB C.potential next host a := by
    intro v path
    refine mem_layers_of_reached (C.potential a) (fun u w member => (silentTest.mp (List.mem_filter.mp member).2).2) ?_
    induction path with
    | refl => exact .refl
    | tail before step ih =>
        exact ih.tail (List.mem_filter.mpr
          ⟨(lists (related_of_silent C (hosted a) before) _).mpr step.1, silentTest.mpr step.2⟩)
  unfold decideStep
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t₁, member, inner⟩
    obtain ⟨t₂, inNext, test⟩ := List.any_eq_true.mp inner
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Ne, silentTest] at test
    obtain ⟨shown, notSilent⟩ := test
    have related₁ := related_of_silent C (hosted a) (silentPath member)
    rcases C.readStep related₁ ((lists related₁ t₂).mp inNext) with silent | ⟨b', stepped, -, shown'⟩
    · exact absurd silent notSilent
    · rwa [C.shows_unique shown' ((showsAgrees b t₂).mp shown)] at stepped
  · intro stepped
    obtain ⟨t₁, t₂, path, step, shown, notSilent⟩ := observed_step C stepped _ (host a) rfl (hosted a)
    refine ⟨t₁, inReach path, List.any_eq_true.mpr
      ⟨t₂, (lists (related_of_silent C (hosted a) path) t₂).mpr step, ?_⟩⟩
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Ne, silentTest]
    exact ⟨(showsAgrees b t₂).mpr shown, notSilent⟩

/-- **A computable weak hosting decides its source.** A weak correspondence into a target whose successors are
listed, at every state related to a source state, by a function computable on codes, with a related state for every
source term given by a function computable on codes, with `related` and `shows` decidable on codes and `potential`
computable on codes: the one-step relation of the source is decidable on codes. -/
theorem decidable_of_weak {next : target.Term → List target.Term} (nextComputable : CodeComputable next)
    (lists : ∀ ⦃a : source.Term⦄ ⦃t : target.Term⦄, C.related a t → ∀ t', t' ∈ next t ↔ target.Step t t')
    {host : source.Term → target.Term} (hostComputable : CodeComputable host) (hosted : ∀ a, C.related a (host a))
    (relatedDecidable : DecidableOnCodes C.related) (showsDecidable : DecidableOnCodes C.shows)
    (potentialComputable : CodeComputable₂ C.potential) : DecidableSteps source := by
  obtain ⟨relatedTest, relatedTestComputable, relatedAgrees⟩ := relatedDecidable
  obtain ⟨showsTest, showsTestComputable, showsAgrees⟩ := showsDecidable
  exact decidableOnCodes_of_codeComputable
    (decideStep_codeComputable (test_codeComputable relatedTestComputable) (test_codeComputable showsTestComputable)
      potentialComputable nextComputable hostComputable)
    (decideStep_iff C lists hosted relatedAgrees showsAgrees)

/-- **The same, for a target with computable successor lists** (`ComputabilityClasses.ComputableSuccessors`). -/
theorem decidableSteps_of_weak (successors : ComputableSuccessors target) {host : source.Term → target.Term}
    (hostComputable : CodeComputable host) (hosted : ∀ a, C.related a (host a))
    (relatedDecidable : DecidableOnCodes C.related) (showsDecidable : DecidableOnCodes C.shows)
    (potentialComputable : CodeComputable₂ C.potential) : DecidableSteps source := by
  obtain ⟨next, nextComputable, exact⟩ := successors
  exact decidable_of_weak C nextComputable (fun _ t _ t' => exact t t') hostComputable hosted relatedDecidable
    showsDecidable potentialComputable

/-- **A computable strict hosting decides its source**, with neither `related` nor `potential` computable: a strict
weak correspondence, a related state for every source term given by a function computable on codes, the successors
of those states listed by a function computable on codes, and `shows` decidable on codes. -/
theorem decidable_of_strict (strict : Strict C) {host : source.Term → target.Term}
    (hostComputable : CodeComputable host) (hosted : ∀ a, C.related a (host a))
    {next : target.Term → List target.Term} (nextComputable : CodeComputable next)
    (lists : ∀ a t', t' ∈ next (host a) ↔ target.Step (host a) t')
    (showsDecidable : DecidableOnCodes C.shows) : DecidableSteps source := by
  obtain ⟨showsTest, showsTestComputable, showsAgrees⟩ := showsDecidable
  refine decidableOnCodes_of_codeComputable
    (decideStrict_codeComputable (test_codeComputable showsTestComputable) nextComputable hostComputable)
    fun a b => ?_
  unfold decideStrict
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t, inNext, shown⟩
    obtain ⟨b', stepped, -, shown'⟩ := strict.observed (hosted a) ((lists a t).mp inNext)
    rwa [C.shows_unique shown' ((showsAgrees b t).mp shown)] at stepped
  · intro stepped
    obtain ⟨t, step, -, shown⟩ := strict.forward_one (hosted a) stepped
    exact ⟨t, (lists a t).mpr step, (showsAgrees b t).mpr shown⟩

/-- **The same, for a target with computable successor lists.** -/
theorem decidableSteps_of_strict (strict : Strict C) (successors : ComputableSuccessors target)
    {host : source.Term → target.Term} (hostComputable : CodeComputable host) (hosted : ∀ a, C.related a (host a))
    (showsDecidable : DecidableOnCodes C.shows) : DecidableSteps source := by
  obtain ⟨next, nextComputable, exact⟩ := successors
  exact decidable_of_strict C strict hostComputable hosted nextComputable (fun a t' => exact (host a) t')
    showsDecidable

end Decision

/-! ## Targets whose codes are Mathlib's encodings

When the target's terms are coded by Mathlib's encodings, every number decodes to at most one target term, so the
codes of target terms are enumerable. A related state is then found by search, and the hypothesis of a computable
related state reduces to the existence of one. The hypothesis is needed only for targets whose codes are not
enumerable (`Hosting.Limits.Controls.hidden_no_host`). -/

section Encoded

variable {source target : GSLT.{0}} [Primcodable source.Term] [Primcodable target.Term]
variable [Coded source.Term] [Coded target.Term]

/-- **A related state is found by search** when `related` is decidable on codes, every source term has a related
state, and the codes are Mathlib's encodings: the first number that decodes to a related state. -/
theorem host_of_encoded (codeSource : ∀ a : source.Term, code a = Encodable.encode a)
    (codeTarget : ∀ t : target.Term, code t = Encodable.encode t) {related : source.Term → target.Term → Prop}
    (relatedDecidable : DecidableOnCodes related) (hosted : ∀ a, ∃ t, related a t) :
    ∃ host : source.Term → target.Term, CodeComputable host ∧ ∀ a, related a (host a) := by
  obtain ⟨test, testComputable, agrees⟩ := ComputablePred.computable_iff.mp
    ((decidableOnCodes_iff codeSource codeTarget related).mp relatedDecidable)
  have tested : ∀ a t, test (a, t) = true ↔ related a t := fun a t => by
    rw [show related a t = (fun p : source.Term × target.Term => related p.1 p.2) (a, t) from rfl, agrees]
  let found : source.Term → ℕ → Option target.Term := fun a n =>
    (Encodable.decode n : Option target.Term).bind fun t => cond (test (a, t)) (some t) none
  have foundComputable : Computable₂ found :=
    Computable.option_bind (Computable.decode.comp Computable.snd)
      (Computable.cond (testComputable.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
        (Computable.option_some.comp Computable.snd) (Computable.const none)).to₂
  have found_spec : ∀ a n t, t ∈ found a n → related a t := by
    intro a n t member
    obtain ⟨t', -, chosen⟩ := Option.mem_bind_iff.mp member
    cases passes : test (a, t')
    · rw [passes] at chosen
      cases chosen
    · rw [passes] at chosen
      cases chosen
      exact (tested a _).mp passes
  have dom : ∀ a, (Nat.rfindOpt (found a)).Dom := fun a => by
    obtain ⟨t, related⟩ := hosted a
    refine Nat.rfindOpt_dom.mpr ⟨Encodable.encode t, t, ?_⟩
    show (Encodable.decode (Encodable.encode t) : Option target.Term).bind _ = some t
    rw [Encodable.encodek, Option.bind_some, (tested a t).mpr related]
    rfl
  refine ⟨fun a => (Nat.rfindOpt (found a)).get (dom a),
    codeComputable_of_computable codeSource codeTarget
      ((Partrec.rfindOpt foundComputable).of_eq_tot fun a => Part.get_mem (dom a)), fun a => ?_⟩
  obtain ⟨n, member⟩ := Nat.rfindOpt_spec (Part.get_mem (dom a))
  exact found_spec a n _ member

variable (C : WeakCorrespondence source target)

/-- **A computable weak hosting decides its source, on targets coded by Mathlib's encodings**, with no computable
choice of related states: it is enough that every source term has a related state. -/
theorem decidable_of_weak_encoded (codeSource : ∀ a : source.Term, code a = Encodable.encode a)
    (codeTarget : ∀ t : target.Term, code t = Encodable.encode t) {next : target.Term → List target.Term}
    (nextComputable : CodeComputable next)
    (lists : ∀ ⦃a : source.Term⦄ ⦃t : target.Term⦄, C.related a t → ∀ t', t' ∈ next t ↔ target.Step t t')
    (hosted : ∀ a, ∃ t, C.related a t) (relatedDecidable : DecidableOnCodes C.related)
    (showsDecidable : DecidableOnCodes C.shows) (potentialComputable : CodeComputable₂ C.potential) :
    DecidableSteps source := by
  obtain ⟨host, hostComputable, hostRelated⟩ := host_of_encoded codeSource codeTarget relatedDecidable hosted
  exact decidable_of_weak C nextComputable lists hostComputable hostRelated relatedDecidable showsDecidable
    potentialComputable

end Encoded

end Mettapedia.GSLT.Compilation.Hosting.Limits

#print axioms Mettapedia.GSLT.Compilation.Hosting.Limits.mem_layers_of_reached
#print axioms Mettapedia.GSLT.Compilation.Hosting.Limits.observed_step
#print axioms Mettapedia.GSLT.Compilation.Hosting.Limits.decideStep_iff
#print axioms Mettapedia.GSLT.Compilation.Hosting.Limits.decidable_of_weak
#print axioms Mettapedia.GSLT.Compilation.Hosting.Limits.decidableSteps_of_weak
#print axioms Mettapedia.GSLT.Compilation.Hosting.Limits.decidable_of_strict
#print axioms Mettapedia.GSLT.Compilation.Hosting.Limits.decidableSteps_of_strict
#print axioms Mettapedia.GSLT.Compilation.Hosting.Limits.host_of_encoded
#print axioms Mettapedia.GSLT.Compilation.Hosting.Limits.decidable_of_weak_encoded
