module

public import Mettapedia.Logic.TierZero.Certification.DeBruijn
public import Mettapedia.Logic.TierZero.WitnessGraph
public import Mettapedia.Logic.DerivationGraph.Schedules
public import Mettapedia.Logic.RuleMulticategoryGraphs

/-!
# Certificates with sharing, run on rule algebras

A firing history is a **derivation graph** (`Logic.DerivationGraph.Node`): nodes in order, each
naming a conclusion, a witness and the earlier nodes it cites as premises, so a subproof cited
twice is stored once. Running such a certificate on a rule algebra of the witness presentation
`ofWitness I` (`run`) is the shared replay loop `DerivationGraph.replayWith` with one local step
(`step`): the local test of the rule interface on the conclusions of the cited values, then the
algebra's rule operation on their theorem values.

## Results

* **The run is natural in the algebra** (`run_map`): a homomorphism of algebras commutes with
  running a certificate. So the run on any algebra is the interpretation of the run on the
  generated algebra, whose values are the derivations the certificate unfolds to
  (`run_eq_interpret`): sharing does not break the correspondence between a certificate and its
  derivations.
* **Node for node, the run is the shared graph checker**: on any algebra, the conclusions the run
  caches are exactly the cache of `DerivationGraph.replay` (`run_replay`, `run_eq_replay`). So the
  verdict and the conclusions do not depend on the algebra (`run_isSome_iff`,
  `run_conclusions`): whether a certificate passes is decided by the local tests alone.
* **Every computed value is reachable** (`run_reachable`), so the conclusions of a passing
  certificate are provable (`run_provable`).
* **And it is the tier-0 walk, node for node**: on the tier-0 proof list that encodes a graph
  (`PresentationTransport.encodeGraph`), the tier-0 kernel's walk produces exactly the conclusions
  the run caches on any algebra (`tierZero_walk_eq_run`, through the existing
  `PresentationTransport.replay_encoded_graph`).
* **The laws of the shared loop hold on every algebra**: the run of a concatenation composes the
  runs (`run_append`), and a reordering that keeps every premise before its consumer moves each
  value with its node (`run_permute`).
* **Sharing compresses exponentially**: a graph of `n + 1` nodes, each citing the previous one
  twice, is accepted with one local test per node, and its last node unfolds to a derivation of
  `2 ^ (n + 1) - 1` rule applications (`Controls.doubling_sizes`, on the algebra of sizes
  `sizeAlgebra`, which counts the nodes of the finite certificate tree a derivation erases to:
  `interpret_sizeAlgebra`).

Controls: a graph citing one subproof twice is accepted; a graph citing a node that does not
exist yet is refused (`Controls`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Graphs

open Mettapedia.TypeTheory Mettapedia.TypeTheory.JudgmentDerivation Mettapedia.OSLF.NativeTypes
open Mettapedia.Logic (RuleWitness)

universe u v w x y a b

variable {J : Type u}

/-! ## Rule arguments from cited values -/

/-- The second components of a list of dependent pairs, at the positions of the list of their
first components: the arguments of a rule whose premises are the cited conclusions. -/
def premiseArgs {β : J → Type a} : (values : List (Σ j, β j)) →
    (i : Fin (values.map Sigma.fst).length) → β ((values.map Sigma.fst).get i)
  | [], i => i.elim0
  | v :: _, ⟨0, _⟩ => v.2
  | _ :: values, ⟨i + 1, h⟩ => premiseArgs values ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Every argument is the value of a cited entry. -/
theorem premiseArgs_mem {β : J → Type a} : ∀ (values : List (Σ j, β j))
    (i : Fin (values.map Sigma.fst).length),
    (⟨(values.map Sigma.fst).get i, premiseArgs values i⟩ : Σ j, β j) ∈ values
  | [], i => i.elim0
  | _ :: _, ⟨0, _⟩ => List.mem_cons_self
  | _ :: values, ⟨i + 1, h⟩ =>
      List.mem_cons_of_mem _ (premiseArgs_mem values ⟨i, Nat.lt_of_succ_lt_succ h⟩)

/-- Mapping the second components maps the arguments. -/
theorem premiseArgs_map {β : J → Type a} {γ : J → Type b} (g : ∀ j, β j → γ j) :
    ∀ (values : List (Σ j, β j)) (i : ℕ)
      (h : i < ((values.map fun v => (⟨v.1, g v.1 v.2⟩ : Σ j, γ j)).map Sigma.fst).length)
      (h' : i < (values.map Sigma.fst).length),
      HEq (premiseArgs (values.map fun v => (⟨v.1, g v.1 v.2⟩ : Σ j, γ j)) ⟨i, h⟩)
        (g _ (premiseArgs values ⟨i, h'⟩))
  | [], _, _, h' => absurd h' (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => HEq.rfl
  | _ :: values, i + 1, h, h' =>
      premiseArgs_map g values i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')

/-- A homomorphism acts on theorem values, keeping conclusions. -/
def onValue {S : Signature.{u}} {A : Algebra.{u, a} S} {B : Algebra.{u, b} S} (h : Hom A B)
    (x : A.Value) : B.Value :=
  ⟨x.1, h.map x.2⟩

/-! ## Replay is natural in its values -/

section Natural

variable {W : Type v} {Origin : Type w}

/-- **Replay is natural in its values**: a map of values that commutes with the local steps
commutes with the shared replay. -/
theorem replayWith_map {α : Type x} {β : Type y} (f : α → β)
    {source : DerivationGraph.Node J W Origin → List α → Option α}
    {target : DerivationGraph.Node J W Origin → List β → Option β}
    (natural : ∀ n premises, target n (premises.map f) = (source n premises).map f) :
    ∀ (cache : Array α) (nodes : List (DerivationGraph.Node J W Origin)),
      DerivationGraph.replayWith target (cache.map f) nodes =
        (DerivationGraph.replayWith source cache nodes).map (Array.map f)
  | _, [] => rfl
  | cache, n :: rest => by
      simp only [DerivationGraph.replayWith, RuleWitness.lookupPremises_map]
      cases DerivationGraph.lookupPremises cache n.parents with
      | none => rfl
      | some premises =>
          simp only [Option.map_some, natural]
          cases source n premises with
          | none => rfl
          | some value =>
              simp only [Option.map_some]
              rw [← Array.map_push]
              exact replayWith_map f natural (cache.push value) rest

end Natural

/-! ## The run of a certificate on an algebra -/

variable {rules : List J → J → Prop} (I : RuleWitness.{u, u} rules) {Origin : Type w}

/-- **One node on an algebra**: if the local test accepts the conclusions of the cited values,
the rule operation builds the node's theorem from their theorem values. -/
def step (A : Algebra.{u, a} (ofWitness I).signature) (n : DerivationGraph.Node J I.W Origin)
    (premises : List A.Value) : Option A.Value :=
  if h : I.isInstance n.witness (premises.map Sigma.fst) n.conclusion = true then
    some ⟨n.conclusion, A.conclude (judgment := n.conclusion)
      ⟨⟨(n.witness, premises.map Sigma.fst, n.conclusion), h⟩, rfl⟩
      fun p => premiseArgs premises p.down⟩
  else none

/-- **Run a derivation-graph certificate on an algebra**: the shared replay loop with the
algebra's step. -/
def run (A : Algebra.{u, a} (ofWitness I).signature) :
    Array A.Value → List (DerivationGraph.Node J I.W Origin) → Option (Array A.Value) :=
  DerivationGraph.replayWith (step I A)

variable {I}

/-- Rule operations at equal premise lists agree on corresponding arguments. -/
theorem conclude_congr (B : Algebra.{u, b} (ofWitness I).signature) {w : I.W} {c : J}
    {ps qs : List J} (same : qs = ps) {accepted : I.isInstance w ps c = true}
    {accepted' : I.isInstance w qs c = true}
    {args : (p : ULift (Fin ps.length)) → B.Carrier (ps.get p.down)}
    {args' : (p : ULift (Fin qs.length)) → B.Carrier (qs.get p.down)}
    (corresponding : ∀ (i : ℕ) (hq : i < qs.length) (hp : i < ps.length),
      HEq (args' ⟨⟨i, hq⟩⟩) (args ⟨⟨i, hp⟩⟩)) :
    B.conclude (judgment := c) ⟨⟨(w, qs, c), accepted'⟩, rfl⟩ args' =
      B.conclude (judgment := c) ⟨⟨(w, ps, c), accepted⟩, rfl⟩ args := by
  subst same
  exact congrArg _ (funext fun p => eq_of_heq (corresponding p.down.1 p.down.2 p.down.2))

/-- One node: a homomorphism of algebras commutes with the step. -/
theorem step_map {A : Algebra.{u, a} (ofWitness I).signature}
    {B : Algebra.{u, b} (ofWitness I).signature} (h : Hom A B)
    (n : DerivationGraph.Node J I.W Origin) (premises : List A.Value) :
    step I B n (premises.map (onValue h)) = (step I A n premises).map (onValue h) := by
  have same : (premises.map (onValue h)).map Sigma.fst = premises.map Sigma.fst := by
    rw [List.map_map]
    rfl
  have tests := congrArg (fun l => I.isInstance n.witness l n.conclusion = true) same
  unfold step
  by_cases test : I.isInstance n.witness (premises.map Sigma.fst) n.conclusion = true
  · have test' : I.isInstance n.witness ((premises.map (onValue h)).map Sigma.fst)
        n.conclusion = true := tests.mpr test
    rw [dite_eq_left test', dite_eq_left test, Option.map_some]
    refine congrArg some (Sigma.ext rfl (heq_of_eq ?_))
    exact (conclude_congr B same fun i hq hp =>
      premiseArgs_map (fun _ => h.map) premises i hq hp).trans (h.map_conclude _ _).symm
  · have test' : ¬ I.isInstance n.witness ((premises.map (onValue h)).map Sigma.fst)
        n.conclusion = true := fun accepted => test (tests.mp accepted)
    rw [dite_eq_right test', dite_eq_right test, Option.map_none]

/-- **The run is natural in the algebra.** -/
theorem run_map {A : Algebra.{u, a} (ofWitness I).signature}
    {B : Algebra.{u, b} (ofWitness I).signature} (h : Hom A B) (cache : Array A.Value)
    (nodes : List (DerivationGraph.Node J I.W Origin)) :
    run I B (cache.map (onValue h)) nodes = (run I A cache nodes).map (Array.map (onValue h)) :=
  replayWith_map (onValue h) (step_map h) cache nodes

/-- **The run on any algebra is the interpretation of the run on derivations**: a certificate
with sharing denotes the derivations it unfolds to, and every algebra reads them by its
interpretation. -/
theorem run_eq_interpret (A : Algebra.{u, a} (ofWitness I).signature)
    (nodes : List (DerivationGraph.Node J I.W Origin)) :
    run I A #[] nodes =
      (run I (generated _) #[] nodes).map (Array.map fun x => ⟨x.1, interpret A x.2⟩) := by
  have natural := run_map (interpretation A) #[] nodes
  rw [Array.map_empty] at natural
  exact natural

/-! ## Node for node: the run is `DerivationGraph.replay` -/

/-- One node, against the judgment step of the shared replay. -/
theorem step_replay (A : Algebra.{u, a} (ofWitness I).signature)
    (n : DerivationGraph.Node J I.W Origin) (premises : List A.Value) :
    DerivationGraph.judgmentStep I n (premises.map Sigma.fst) =
      (step I A n premises).map Sigma.fst := by
  unfold step DerivationGraph.judgmentStep
  by_cases test : I.isInstance n.witness (premises.map Sigma.fst) n.conclusion = true
  · rw [dite_eq_left test, ite_eq_left test]
    rfl
  · rw [dite_eq_right test, ite_eq_right test]
    rfl

/-- **The run is the shared graph checker, node for node**: the conclusions it caches are the
cache of `DerivationGraph.replayFrom`. -/
theorem run_replay (A : Algebra.{u, a} (ofWitness I).signature) (cache : Array A.Value)
    (nodes : List (DerivationGraph.Node J I.W Origin)) :
    (run I A cache nodes).map (Array.map Sigma.fst) =
      DerivationGraph.replayFrom I (cache.map Sigma.fst) nodes := by
  rw [← DerivationGraph.replayWith_judgmentStep]
  exact (replayWith_map Sigma.fst (step_replay A) cache nodes).symm

/-- From the empty cache, the conclusions the run caches are `DerivationGraph.replay`. -/
theorem run_eq_replay (A : Algebra.{u, a} (ofWitness I).signature)
    (nodes : List (DerivationGraph.Node J I.W Origin)) :
    (run I A #[] nodes).map (Array.map Sigma.fst) = DerivationGraph.replay I nodes :=
  (run_replay A #[] nodes).trans
    (congrArg (fun c => DerivationGraph.replayFrom I c nodes) Array.map_empty)

/-- The conclusions computed on two algebras agree. -/
theorem run_conclusions (A : Algebra.{u, a} (ofWitness I).signature)
    (B : Algebra.{u, b} (ofWitness I).signature)
    (nodes : List (DerivationGraph.Node J I.W Origin)) :
    (run I A #[] nodes).map (Array.map Sigma.fst) =
      (run I B #[] nodes).map (Array.map Sigma.fst) :=
  (run_eq_replay A nodes).trans (run_eq_replay B nodes).symm

/-- **The verdict does not depend on the algebra.** -/
theorem run_isSome_iff (A : Algebra.{u, a} (ofWitness I).signature)
    (B : Algebra.{u, b} (ofWitness I).signature)
    (nodes : List (DerivationGraph.Node J I.W Origin)) :
    (run I A #[] nodes).isSome = (run I B #[] nodes).isSome := by
  simpa only [Option.isSome_map] using congrArg Option.isSome (run_conclusions A B nodes)

/-! ## Reachability and provability -/

/-- A node's value is reachable when the values it cites are. -/
theorem step_reachable (A : Algebra.{u, a} (ofWitness I).signature)
    {n : DerivationGraph.Node J I.W Origin} {premises : List A.Value} {x : A.Value}
    (cited : ∀ y ∈ premises, A.Reachable y.2) (h : step I A n premises = some x) :
    A.Reachable x.2 := by
  unfold step at h
  split at h
  · cases h
    exact .conclude _ _ fun p => cited _ (premiseArgs_mem premises p.down)
  · cases h

/-- **Every value a run computes is reachable.** -/
theorem run_reachable (A : Algebra.{u, a} (ofWitness I).signature) :
    ∀ (cache : Array A.Value) (nodes : List (DerivationGraph.Node J I.W Origin))
      (out : Array A.Value),
      (∀ x ∈ cache, A.Reachable x.2) → run I A cache nodes = some out →
        ∀ x ∈ out, A.Reachable x.2
  | cache, [], out, ok, h => by
      obtain rfl : cache = out := Option.some.inj h
      exact ok
  | cache, n :: rest, out, ok, h => by
      change DerivationGraph.replayWith (step I A) cache (n :: rest) = some out at h
      simp only [DerivationGraph.replayWith] at h
      cases found : DerivationGraph.lookupPremises cache n.parents with
      | none => simp only [found, reduceCtorEq] at h
      | some premises =>
          cases computed : step I A n premises with
          | none => simp only [found, computed, reduceCtorEq] at h
          | some x =>
              simp only [found, computed] at h
              refine run_reachable A (cache.push x) rest out ?_ h
              intro y mem
              rcases Array.mem_push.mp mem with mem | rfl
              · exact ok y mem
              · exact step_reachable A (fun y cited =>
                  ok y (DerivationGraph.lookupPremises_mem cache found y cited)) computed

/-- **The conclusions of a passing certificate are provable.** -/
theorem run_provable (A : Algebra.{u, a} (ofWitness I).signature)
    {nodes : List (DerivationGraph.Node J I.W Origin)} {out : Array A.Value}
    (h : run I A #[] nodes = some out) :
    ∀ x ∈ out, (ofWitness I).signature.Provable x.1 :=
  fun x mem => Algebra.Reachable.provable (run_reachable A #[] nodes out (by simp) h x mem)

/-! ## The laws of the shared loop -/

/-- The run of a concatenation is the composite of the runs. -/
theorem run_append (A : Algebra.{u, a} (ofWitness I).signature) (cache : Array A.Value)
    (xs ys : List (DerivationGraph.Node J I.W Origin)) :
    run I A cache (xs ++ ys) = (run I A cache xs).bind fun c => run I A c ys :=
  DerivationGraph.replayWith_append (step I A) cache xs ys

/-- **Schedule independence**: a reordering of the nodes that keeps every premise before its
consumer, with its references relocated, is accepted when the original is, and every node keeps
its value at its new position. -/
theorem run_permute (A : Algebra.{u, a} (ofWitness I).signature)
    (nodes : List (DerivationGraph.Node J I.W Origin)) (π : Equiv.Perm (Fin nodes.length))
    (respects : DerivationGraph.Respects nodes π) {cache : Array A.Value}
    (accepted : run I A #[] nodes = some cache) :
    ∃ cache', run I A #[] (DerivationGraph.permute nodes π) = some cache' ∧
      ∀ i : Fin nodes.length, cache'[(π i : ℕ)]? = cache[(i : ℕ)]? :=
  DerivationGraph.replayWith_permute (step I A) (fun _ _ => rfl) nodes π respects accepted

/-! ## The tier-0 walk -/

/-- **The tier-0 walk computes the run's conclusions, node for node**: on the tier-0 proof list
encoding a graph, the walk of the tier-0 kernel produces exactly the conclusions that the run
caches on any algebra. -/
theorem tierZero_walk_eq_run [DecidableEq J] (A : Algebra.{u, a} (ofWitness I).signature)
    (nodes : List (DerivationGraph.Node J I.W Origin)) :
    (PresentationTransport.encodeGraph I #[] nodes).bind
        (Mettapedia.Logic.TierZero.run (P := PresentationTransport.ofWitness I) [] []) =
      (run I A #[] nodes).map fun c => (c.map Sigma.fst).toList := by
  refine (PresentationTransport.replay_encoded_graph (O := Origin) I #[] nodes).trans ?_
  refine (congrArg (Option.map Array.toList) (run_eq_replay A nodes)).symm.trans ?_
  exact Option.map_map _ _ _

/-! ## Sizes -/

/-- **The algebra of sizes**: a derivation's number of rule applications. -/
def sizeAlgebra (P : Certificates.Presentation.{u}) : Algebra.{u, 0} P.signature where
  Carrier _ := ℕ
  conclude _ args := 1 + (List.ofFn fun i => args ⟨i⟩).sum

/-- The algebra of sizes counts the nodes of the finite certificate tree a derivation erases
to. -/
theorem interpret_sizeAlgebra {P : Certificates.Presentation.{u}} {j : P.Judgment}
    (d : P.Derivation j) :
    interpret (sizeAlgebra P) d = (Certificates.Tree.erase d).nodeCount := by
  refine JudgmentDerivation.Derivation.rec (motive := fun _ d =>
    interpret (sizeAlgebra P) d = (Certificates.Tree.erase d).nodeCount) ?_ d
  intro _ _ premises ih
  exact congrArg (fun f => 1 + (List.ofFn f).sum) (funext fun i => ih ⟨i⟩)

/-! ## Controls -/

namespace Controls

open DeBruijn.Controls

/-- `⊢ 0`, then `0 ⊢ 2` citing it, then `2 ⊢ 4` citing that: with sharing, a second citation
of the first node costs nothing. -/
def chain : List (DerivationGraph.Node ℕ Bool Unit) :=
  [⟨0, true, [], ()⟩, ⟨2, false, [0], ()⟩, ⟨4, false, [1], ()⟩, ⟨2, false, [0], ()⟩]

/-- A node citing a node that does not exist yet. -/
def forward : List (DerivationGraph.Node ℕ Bool Unit) :=
  [⟨2, false, [1], ()⟩, ⟨0, true, [], ()⟩]

/-- The truncation algebra of the even rules. -/
abbrev evenTrunc : Algebra.{0, 0} (ofWitness evenWitness).signature :=
  Algebra.truncation _

theorem chain_accepted : (run evenWitness evenTrunc #[] chain).isSome = true := by
  decide

theorem forward_refused : (run evenWitness evenTrunc #[] forward).isSome = false := by
  decide

/-- The rules `⊢ 0` and `n, n ⊢ n + 1`. -/
def dupRules (ps : List ℕ) (j : ℕ) : Prop :=
  (ps = [] ∧ j = 0) ∨ ∃ n, ps = [n, n] ∧ j = n + 1

/-- Witness `true` names `⊢ 0`, witness `false` names `n, n ⊢ n + 1`. -/
def dupTest : Bool → List ℕ → ℕ → Bool
  | true, ps, j => decide (ps = [] ∧ j = 0)
  | false, [a, b], j => decide (a = b ∧ j = a + 1)
  | false, _, _ => false

abbrev dupWitness : RuleWitness.{0, 0} dupRules where
  W := Bool
  isInstance := dupTest
  sound := by
    intro w ps j h
    cases w with
    | true => exact Or.inl (by simpa [dupTest] using h)
    | false =>
        match ps, h with
        | [a, b], h =>
            obtain ⟨rfl, rfl⟩ := by simpa [dupTest] using h
            exact Or.inr ⟨a, rfl, rfl⟩
  complete := by
    rintro ps j (⟨rfl, rfl⟩ | ⟨n, rfl, rfl⟩)
    · exact ⟨true, by simp [dupTest]⟩
    · exact ⟨false, by simp [dupTest]⟩

/-- `⊢ 0`, then `n + 1` from `n` cited twice: `n + 1` nodes. -/
def doubling : ℕ → List (DerivationGraph.Node ℕ dupWitness.W Unit)
  | 0 => [⟨0, true, [], ()⟩]
  | n + 1 => doubling n ++ [⟨n + 1, false, [n, n], ()⟩]

theorem doubling_length : ∀ n, (doubling n).length = n + 1
  | 0 => rfl
  | n + 1 => by simp [doubling, doubling_length n]

/-- **Sharing compresses exponentially**: the graph `doubling n` is accepted, and its node `i`
unfolds to a derivation of `2 ^ (i + 1) - 1` rule applications. -/
theorem doubling_sizes (n : ℕ) :
    ∃ c, run dupWitness (sizeAlgebra (ofWitness dupWitness)) #[] (doubling n) = some c ∧
      c.size = n + 1 ∧ ∀ (i : ℕ) (h : i < c.size), c[i] = ⟨i, 2 ^ (i + 1) - 1⟩ := by
  induction n with
  | zero =>
      refine ⟨#[⟨(0 : ℕ), (1 : ℕ)⟩], rfl, rfl, ?_⟩
      intro i h
      obtain rfl : i = 0 := by simpa using h
      rfl
  | succ n ih =>
      obtain ⟨c, hc, size, entries⟩ := ih
      have last : c[n]? = some ⟨n, 2 ^ (n + 1) - 1⟩ := by
        rw [Array.getElem?_eq_getElem (by omega), entries n (by omega)]
      refine ⟨c.push ⟨n + 1, 1 + 2 * (2 ^ (n + 1) - 1)⟩, ?_, by simp [size], ?_⟩
      · rw [doubling, run_append, hc, Option.bind_some]
        have found : DerivationGraph.lookupPremises c [n, n] =
            some [⟨n, 2 ^ (n + 1) - 1⟩, ⟨n, 2 ^ (n + 1) - 1⟩] := by
          simp only [DerivationGraph.lookupPremises, last, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def]
        have computed : step dupWitness (sizeAlgebra (ofWitness dupWitness))
            (⟨n + 1, false, [n, n], ()⟩ : DerivationGraph.Node ℕ dupWitness.W Unit)
            [⟨n, 2 ^ (n + 1) - 1⟩, ⟨n, 2 ^ (n + 1) - 1⟩] =
              some ⟨n + 1, 1 + 2 * (2 ^ (n + 1) - 1)⟩ := by
          unfold step
          split
          · have value : 1 + ((2 ^ (n + 1) - 1) + ((2 ^ (n + 1) - 1) + 0)) =
                1 + 2 * (2 ^ (n + 1) - 1) := by
              omega
            exact congrArg some (Sigma.ext rfl (heq_of_eq value))
          · rename_i refused
            exact absurd (show dupTest false [n, n] (n + 1) = true by simp [dupTest]) refused
        change DerivationGraph.replayWith (step dupWitness _) c [_] = _
        simp only [DerivationGraph.replayWith, found, computed]
      · intro i h
        rw [Array.getElem_push]
        split
        · rename_i lt
          exact entries i lt
        · rename_i nlt
          have hi : i = n + 1 := by
            have grow : (c.push (⟨n + 1, 1 + 2 * (2 ^ (n + 1) - 1)⟩ :
                (sizeAlgebra (ofWitness dupWitness)).Value)).size = c.size + 1 := by simp
            omega
          subst hi
          have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
          have h2 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [pow_succ, mul_comm]
          rw [h2]
          have value : 1 + 2 * (2 ^ (n + 1) - 1) = 2 * 2 ^ (n + 1) - 1 := by omega
          exact Sigma.ext rfl (heq_of_eq value)

end Controls

end Mettapedia.Logic.TierZero.Certification.Graphs
