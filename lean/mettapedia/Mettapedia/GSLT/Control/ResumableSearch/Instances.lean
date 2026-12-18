module

public import Mettapedia.GSLT.Control.ResumableSearch.Assignments
public import Mettapedia.GSLT.Control.ResumableSearch.Conversions

/-!
# Proofs as trees of rule instances, generated from their conclusions

In `Derivations` a node names a position of a supply. The complete supply of
`ContextualEnumeration` decodes one rule instance at infinitely many positions, so one proof
appeared there once per choice of positions. Here a node names the instance itself, a site with
an assignment, and the cursor compares proofs as values.

- `rules`, `Proof`, `Proves`: certificate trees whose witnesses are instances. A tree replays
  exactly when it proves its conclusion (`proves_holds`, `exists_proof`).
- `relabel`: reading positions as the instances they name. Every accepted position tree reads
  as an accepted instance tree (`relabel_proves`), positions naming one instance read as one
  proof (`relabel_same`), and with an onto supply every proof is read (`relabel_onto`).
- `Provider`: for a judgment and a size, finitely many instances concluding the judgment,
  eventually all of them. `trees` builds the proofs of a judgment from the judgment down, so a
  question never waits for codes of unrelated instances. `presentation` is sound and complete
  for every provider, and a supply is one provider (`Provider.ofSupply`).
- `exhausts_of_rank`: an exact provider and a rank lowered by every rule certify that the cursor
  has published every proof.
- `Examples`: the four proofs of a word, published and exhausted at the third round; one proof
  of a judgment whose rule has an input occurring only in premises; an unknown function whose two
  solutions agree on the premise, each the only proof of its conclusion; and a goal whose first
  listed rule derives it from itself, found through the second rule at the second round, with
  every longer proof published later and no round exhausting it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.ResumableSearch.Instances

open Mettapedia.Logic
open Mettapedia.OSLF.Binding (Signature Ctx)
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Correctness
open PresentationSearch (Supply Choice)

/-! ## Certificate trees -/

section Trees

variable {J W : Type}

/-- The height of a certificate tree. -/
def height : Derivation J W → Nat
  | .node _ _ _ children => Finset.univ.sup (fun i => height (children i)) + 1

theorem height_child {j : J} {w : W} {n : Nat} {children : Fin n → Derivation J W} (i : Fin n) :
    height (children i) < height (.node j w n children) := by
  simp only [height]
  exact Nat.lt_succ_of_le (Finset.le_sup (f := fun i => height (children i)) (Finset.mem_univ i))

/-- A node read from a list of children is the node of the function the list enumerates. -/
theorem node_ofFn (j : J) (w : W) {n : Nat} (children : Fin n → Derivation J W) :
    Derivation.node j w (List.ofFn children).length (List.ofFn children).get = .node j w n children := by
  have general : ∀ (m : Nat) (same : m = n) (f : Fin m → Derivation J W),
      (∀ i, f i = children (Fin.cast same i)) → Derivation.node j w m f = .node j w n children := by
    rintro m rfl f pointwise
    congr
    funext i
    exact pointwise i
  exact general _ List.length_ofFn _ fun i => by simp; rfl

/-- Every way of choosing one item for each position of a list. -/
def forest {T : Type} (choose : J → List T) : List J → List (List T)
  | [] => [[]]
  | j :: js => (choose j).flatMap fun t => (forest choose js).map (t :: ·)

theorem mem_forest_ofFn {T : Type} {choose : J → List T} :
    ∀ {n : Nat} (g : Fin n → J) (f : Fin n → T), (∀ i, f i ∈ choose (g i)) →
      List.ofFn f ∈ forest choose (List.ofFn g)
  | 0, _, _, _ => by simp [forest]
  | _ + 1, g, f, each => by
      rw [List.ofFn_succ, List.ofFn_succ, forest]
      exact List.mem_flatMap.mpr ⟨f 0, each 0, List.mem_map.mpr
        ⟨_, mem_forest_ofFn (fun i => g i.succ) (fun i => f i.succ) (fun i => each i.succ), rfl⟩⟩

theorem forall₂_of_mem_forest {T : Type} {choose : J → List T} :
    ∀ {js : List J} {ts : List T}, ts ∈ forest choose js → List.Forall₂ (fun j t => t ∈ choose j) js ts
  | [], ts, member => by
      simp only [forest, List.mem_singleton] at member
      subst member
      exact .nil
  | _ :: _, _, member => by
      obtain ⟨t, here, rest⟩ := List.mem_flatMap.mp member
      obtain ⟨ts', inside, rfl⟩ := List.mem_map.mp rest
      exact .cons here (forall₂_of_mem_forest inside)

end Trees

/-! ## Instances as witnesses -/

section Instances

variable {S : Signature} {Head : Type} {arity : Head → List (Ctx S × S.Srt)}
  (G : Mettapedia.GSLT.Compilation.Correctness.Presentation arity) (B : Frame S)

/-- The rule predicate of a presentation: some site under some assignment has these premises
and this conclusion. -/
def Licensed (premises : List (Judgment arity B)) (conclusion : Judgment arity B) : Prop :=
  ∃ r : Choice G B, r.premises = premises ∧ r.conclusion = conclusion

theorem derives_iff (j : Judgment arity B) : Derives (Licensed G B) j ↔ G.Holds j := by
  constructor
  · intro h
    induction h with
    | node ps out licensed _ ih =>
        obtain ⟨r, rfl, rfl⟩ := licensed
        exact .rule r.site r.values fun p m => ih _ (List.mem_map.mpr ⟨p, m, rfl⟩)
  · intro h
    induction h with
    | rule site assignment _ ih =>
        let r : Choice G B := ⟨site, assignment⟩
        refine .node r.premises _ ⟨r, rfl, rfl⟩ ?_
        intro p m
        obtain ⟨a, ma, rfl⟩ := List.mem_map.mp m
        exact ih a ma

variable [DecidableEq (Judgment arity B)]

/-- **Instances as witnesses.** A node names the instance it applies: a site with an
assignment. Two positions of a supply that decode to one instance give one witness. -/
def rules : RuleWitness (Licensed G B) where
  W := Choice G B
  isInstance r premises conclusion := decide (r.premises = premises) && decide (r.conclusion = conclusion)
  sound r premises conclusion accepted := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
    exact ⟨r, accepted.1, accepted.2⟩
  complete premises conclusion := by
    rintro ⟨r, rfl, rfl⟩
    exact ⟨r, by simp⟩

/-- A proof: a certificate tree whose nodes name rule instances. -/
abbrev Proof := Derivation (Judgment arity B) (Choice G B)

/-- A proof of a judgment: it replays with its instances and has this conclusion. -/
def Proves (j : Judgment arity B) (d : Proof G B) : Prop :=
  d.valid (rules G B) = true ∧ d.concl = j

variable {G B}

theorem valid_node {j : Judgment arity B} {r : Choice G B} {n : Nat} {children : Fin n → Proof G B} :
    (Derivation.node j r n children : Proof G B).valid (rules G B) = true ↔
      r.premises = List.ofFn (fun i => (children i).concl) ∧ r.conclusion = j ∧
        ∀ i, (children i).valid (rules G B) = true := by
  simp only [Derivation.valid, rules, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.forall_mem_ofFn_iff, id, and_assoc]

/-- **Every proof proves its conclusion.** -/
theorem proves_holds {j : Judgment arity B} {d : Proof G B} (proves : Proves G B j d) : G.Holds j := by
  obtain ⟨valid, rfl⟩ := proves
  exact (derives_iff G B _).mp (Derivation.valid_sound (rules G B) d valid)

/-- **Every judgment the presentation derives has a proof.** -/
theorem exists_proof {j : Judgment arity B} (holds : G.Holds j) : ∃ d, Proves G B j d := by
  obtain ⟨d, valid, concl⟩ := Derives.exists_derivation (rules G B) ((derives_iff G B j).mpr holds)
  exact ⟨d, valid, concl⟩

/-! ## Reading positions as instances -/

/-- All values of a finite family, if each is present. -/
def allSome {α : Type} : {n : Nat} → (Fin n → Option α) → Option (Fin n → α)
  | 0, _ => some Fin.elim0
  | _ + 1, f => (f 0).bind fun head =>
      (allSome fun i => f i.succ).map fun tail => (Fin.cons head tail : Fin _ → α)

theorem allSome_eq_some {α : Type} : ∀ {n : Nat} {f : Fin n → Option α} {g : Fin n → α},
    allSome f = some g ↔ ∀ i, f i = some (g i)
  | 0, f, g => by
      simp only [allSome, Option.some.injEq]
      exact ⟨fun _ i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | _ + 1, f, g => by
      simp only [allSome, Option.bind_eq_some_iff, Option.map_eq_some_iff]
      constructor
      · rintro ⟨head, first, tail, rest, rfl⟩ i
        have later := (allSome_eq_some (f := fun i => f i.succ)).mp rest
        cases i using Fin.cases with
        | zero => simpa using first
        | succ i => simpa using later i
      · intro each
        exact ⟨g 0, each 0, fun i => g i.succ,
          (allSome_eq_some (f := fun i => f i.succ)).mpr (fun i => each i.succ), Fin.cons_self_tail g⟩

/-- **The instance proof a position tree names**, when the supply decodes every position. -/
def relabel (read : Supply G B) : Derivations.Proof arity B → Option (Proof G B)
  | .node j p _ children =>
      (read p).bind fun r => (allSome fun i => relabel read (children i)).map fun named =>
        .node j r _ named

omit [DecidableEq (Judgment arity B)] in
/-- **Positions that name one instance give one proof.** -/
theorem relabel_same (read : Supply G B) {j : Judgment arity B} {p p' n : Nat}
    {children : Fin n → Derivations.Proof arity B} (same : read p = read p') :
    relabel read (.node j p n children) = relabel read (.node j p' n children) := by
  simp only [relabel, same]

/-- **Every accepted position tree names an accepted instance tree** with its conclusion. -/
theorem relabel_proves (read : Supply G B) :
    ∀ (d : Derivations.Proof arity B), d.valid (PresentationSearch.rules read) = true →
      ∃ e, relabel read d = some e ∧ e.valid (rules G B) = true ∧ e.concl = d.concl
  | .node j p n children, valid => by
      simp only [Derivation.valid, Bool.and_eq_true, List.all_eq_true, List.forall_mem_ofFn_iff,
        id] at valid
      obtain ⟨accepted, kids⟩ := valid
      cases given : read p with
      | none =>
          simp [PresentationSearch.rules, OfferedDerivations.rules, given] at accepted
      | some r =>
          have parts : r.premises = List.ofFn (fun i => (children i).concl) ∧ r.conclusion = j := by
            simpa [PresentationSearch.rules, OfferedDerivations.rules, given] using accepted
          have each := fun i => relabel_proves read (children i) (kids i)
          choose named reads namedValid namedConcl using each
          refine ⟨.node j r n named, ?_, ?_, rfl⟩
          · simp only [relabel, given, Option.bind_some, allSome_eq_some.mpr reads, Option.map_some]
          · refine valid_node.mpr ⟨?_, parts.2, namedValid⟩
            rw [parts.1]
            congr 1
            funext i
            exact (namedConcl i).symm

/-- **A position proof names an instance proof.** -/
theorem relabel_of_proves (read : Supply G B) {j : Judgment arity B} {d : Derivations.Proof arity B}
    (proves : Derivations.Proves read j d) : ∃ e, relabel read d = some e ∧ Proves G B j e := by
  obtain ⟨valid, rfl⟩ := proves
  obtain ⟨e, named, accepted, concl⟩ := relabel_proves read d valid
  exact ⟨e, named, accepted, concl⟩

/-- **With an onto supply every instance proof is named by a position proof.** -/
theorem relabel_onto (read : Supply G B) (onto : ∀ r : Choice G B, ∃ p, read p = some r) :
    ∀ (e : Proof G B), e.valid (rules G B) = true →
      ∃ d : Derivations.Proof arity B, d.valid (PresentationSearch.rules read) = true ∧
        d.concl = e.concl ∧ relabel read d = some e
  | .node j r n children, valid => by
      obtain ⟨premises, conclusion, kids⟩ := valid_node.mp valid
      obtain ⟨p, at_⟩ := onto r
      have each := fun i => relabel_onto read onto (children i) (kids i)
      choose positions positionsValid positionsConcl reads using each
      refine ⟨.node j p n positions, ?_, rfl, ?_⟩
      · simp only [Derivation.valid, Bool.and_eq_true, List.all_eq_true, List.forall_mem_ofFn_iff, id]
        refine ⟨?_, positionsValid⟩
        simp only [PresentationSearch.rules, OfferedDerivations.rules, at_, decide_eq_true_eq]
        refine ⟨?_, conclusion⟩
        rw [premises]
        congr 1
        funext i
        exact (positionsConcl i).symm
      · simp only [relabel, at_, Option.bind_some, allSome_eq_some.mpr reads, Option.map_some]

/-! ## Generating proofs from their conclusions -/

variable (G B) in
/-- **A provider of instances.** For a judgment and a size it lists finitely many instances
concluding the judgment, and it lists every instance concluding a judgment at every large
enough size. -/
structure Provider where
  instances : Judgment arity B → Nat → List (Choice G B)
  concludes : ∀ j n r, r ∈ instances j n → r.conclusion = j
  lists : ∀ r : Choice G B, ∃ n, ∀ m, n ≤ m → r ∈ instances r.conclusion m

/-- A supply that reaches every instance is a provider: the instances at the first positions
whose conclusion is the judgment. This tests every position; a provider that reads the
judgment generates far fewer candidates. -/
def Provider.ofSupply (read : Supply G B) (onto : ∀ r : Choice G B, ∃ p, read p = some r) :
    Provider G B where
  instances j n := ((List.range n).filterMap read).filter fun r => decide (r.conclusion = j)
  concludes _ _ _ member := of_decide_eq_true (List.mem_filter.mp member).2
  lists r := by
    obtain ⟨p, at_⟩ := onto r
    exact ⟨p + 1, fun m le => List.mem_filter.mpr
      ⟨List.mem_filterMap.mpr ⟨p, List.mem_range.mpr (by omega), at_⟩, decide_eq_true rfl⟩⟩

variable (P : Provider G B)

/-- The proofs of `j` of height at most `h` whose instances are listed at size `size`, built
from `j` down. -/
def trees (size : Nat) : Nat → Judgment arity B → List (Proof G B)
  | 0, _ => []
  | h + 1, j => (P.instances j size).flatMap fun r =>
      (forest (trees size h) r.premises).map fun ts => .node j r ts.length ts.get

theorem map_concl {ps : List (Judgment arity B)} {ts : List (Proof G B)}
    (each : List.Forall₂ (fun p t => Proves G B p t) ps ts) :
    ts.map Derivation.concl = ps ∧ ∀ t ∈ ts, t.valid (rules G B) = true := by
  induction each with
  | nil => simp
  | cons head _ ih =>
      obtain ⟨valid, concl⟩ := head
      refine ⟨by simp [concl, ih.1], ?_⟩
      intro t member
      rcases List.mem_cons.mp member with rfl | inside
      · exact valid
      · exact ih.2 t inside

/-- **Every generated tree proves its judgment.** -/
theorem trees_sound {size : Nat} :
    ∀ {h : Nat} {j : Judgment arity B} {d : Proof G B}, d ∈ trees P size h j → Proves G B j d
  | 0, _, _, member => by simp [trees] at member
  | _ + 1, j, _, member => by
      simp only [trees] at member
      obtain ⟨r, listed, rest⟩ := List.mem_flatMap.mp member
      obtain ⟨ts, inside, rfl⟩ := List.mem_map.mp rest
      have children := (forall₂_of_mem_forest inside).imp fun _ _ m => trees_sound m
      obtain ⟨concls, valids⟩ := map_concl children
      refine ⟨valid_node.mpr ⟨?_, P.concludes j size r listed, fun i => valids _ (List.get_mem ts i)⟩, rfl⟩
      have reads := congrArg (List.map Derivation.concl) (List.ofFn_get ts)
      rw [List.map_ofFn] at reads
      exact concls.symm.trans reads.symm

/-- Every node of the proof is listed at this size. -/
def Listed (size : Nat) : Proof G B → Prop
  | .node j r _ children => r ∈ P.instances j size ∧ ∀ i, Listed size (children i)

/-- **Every proof is generated** at a height and size that list it. -/
theorem mem_trees {size : Nat} :
    ∀ (d : Proof G B) (h : Nat), d.valid (rules G B) = true → Listed P size d → height d ≤ h →
      d ∈ trees P size h d.concl
  | .node j r n children, h, valid, listed, low => by
      obtain ⟨premises, _, kids⟩ := valid_node.mp valid
      cases h with
      | zero => simp [height] at low
      | succ h =>
          have each : ∀ i, children i ∈ trees P size h (children i).concl := fun i =>
            mem_trees (children i) h (kids i) (listed.2 i)
              (Nat.le_of_lt_succ (lt_of_lt_of_le (height_child i) low))
          simp only [Derivation.concl, trees]
          refine List.mem_flatMap.mpr ⟨r, listed.1, List.mem_map.mpr ⟨List.ofFn children, ?_, node_ofFn j r children⟩⟩
          rw [premises]
          exact mem_forest_ofFn _ _ each

/-- Every accepted proof is listed at every large enough size. -/
theorem eventually_listed :
    ∀ (d : Proof G B), d.valid (rules G B) = true → ∃ N, ∀ m, N ≤ m → Listed P m d
  | .node j r n children, valid => by
      obtain ⟨_, conclusion, kids⟩ := valid_node.mp valid
      obtain ⟨a, here⟩ := P.lists r
      have each := fun i => eventually_listed (children i) (kids i)
      choose bound later using each
      refine ⟨max a (Finset.univ.sup bound), fun m le => ⟨?_, fun i => later i m ?_⟩⟩
      · rw [← conclusion]
        exact here m (le_of_max_le_left le)
      · exact le_trans (Finset.le_sup (Finset.mem_univ i)) (le_of_max_le_right le)

/-- **The proofs of a judgment, generated from it.** The work gives both the size of the
listed instances and the height of the trees. -/
def presentation (j : Judgment arity B) : ResumableSearch.Presentation Unit (Proof G B) (Proves G B j) where
  offer _ n := trees P n n j
  sound _ _ _ member := trees_sound P member
  complete d proves := by
    obtain ⟨valid, concl⟩ := proves
    obtain ⟨N, listed⟩ := eventually_listed P d valid
    refine ⟨(), max N (height d), ?_⟩
    rw [← concl]
    exact mem_trees P d _ valid (listed _ (le_max_left _ _)) (le_max_right _ _)

/-- A rank that every instance lowers from its conclusion to its premises bounds the height of
every proof. -/
theorem height_le_of_rank (rank : Judgment arity B → Nat)
    (descends : ∀ r : Choice G B, ∀ p ∈ r.premises, rank p < rank r.conclusion) :
    ∀ d : Proof G B, d.valid (rules G B) = true → height d ≤ rank d.concl + 1
  | .node j r n children, valid => by
      obtain ⟨premises, conclusion, kids⟩ := valid_node.mp valid
      simp only [height, Derivation.concl, Nat.add_le_add_iff_right]
      refine Finset.sup_le fun i _ => ?_
      have below := descends r (children i).concl (by rw [premises]; exact List.mem_ofFn.mpr ⟨i, rfl⟩)
      rw [conclusion] at below
      exact le_trans (height_le_of_rank rank descends (children i) (kids i)) (by omega)

/-- With an exact provider every accepted proof is listed at every size. -/
theorem listed_of_exact (exact : ∀ (r : Choice G B) (n : Nat), r ∈ P.instances r.conclusion n) :
    ∀ (d : Proof G B), d.valid (rules G B) = true → ∀ size, Listed P size d
  | .node j r n children, valid, size => by
      obtain ⟨_, conclusion, kids⟩ := valid_node.mp valid
      exact ⟨conclusion ▸ exact r size, fun i => listed_of_exact exact (children i) (kids i) size⟩

variable [DecidableEq (Choice G B)]

/-- **A certified exhaustion.** For a provider that lists every instance concluding a
judgment at every size, and a rank lowered by every instance, the cursor has published every
proof of `j` from round `rank j + 2` on. -/
theorem exhausts_of_rank (exact : ∀ (r : Choice G B) (n : Nat), r ∈ P.instances r.conclusion n)
    (rank : Judgment arity B → Nat)
    (descends : ∀ r : Choice G B, ∀ p ∈ r.premises, rank p < rank r.conclusion) (j : Judgment arity B)
    (c : Cursor (batchOf (presentation P j) (Schedule.sequential ()))) (late : rank j + 2 ≤ c.round) :
    c.Exhausts (Proves G B j) := by
  refine Cursor.exhausts_of_closed (r := rank j + 2) (fun d proves => ⟨rank j + 1, by omega, ?_⟩) c late
  obtain ⟨valid, concl⟩ := proves
  refine mem_batchOf.mpr ⟨(), rank j + 1, by simp [Schedule.sequential], ?_⟩
  change d ∈ trees P (rank j + 1) (rank j + 1) j
  have low : height d ≤ rank j + 1 := concl ▸ height_le_of_rank rank descends d valid
  have member := mem_trees P (size := rank j + 1) d (rank j + 1) valid
    (listed_of_exact P exact d valid (rank j + 1)) low
  rwa [concl] at member

/-- **Every proof is eventually published**, under any covering schedule. -/
theorem eventually (j : Judgment arity B) {s : Schedule Unit} (covers : s.Covers)
    (c : Cursor (batchOf (presentation P j) s)) {d : Proof G B} (proves : Proves G B j d) :
    ∃ k, d ∈ (c.resume k).published :=
  (presentation P j).eventually covers c proves

/-- **A closed search under any covering schedule.** The single description offers nothing new
after work `rank j + 1`, so `Presentation.closed_of_finite` gives a round from which every
cursor has published every proof. -/
theorem closed_of_rank (exact : ∀ (r : Choice G B) (n : Nat), r ∈ P.instances r.conclusion n)
    (rank : Judgment arity B → Nat)
    (descends : ∀ r : Choice G B, ∀ p ∈ r.premises, rank p < rank r.conclusion) (j : Judgment arity B)
    {s : Schedule Unit} (covers : s.Covers) :
    ∃ r, ∀ c : Cursor (batchOf (presentation P j) s), r ≤ c.round → c.Exhausts (Proves G B j) := by
  have bounded : ∀ (e : Unit) (n : Nat) (d : Proof G B), d ∈ (presentation P j).offer e n →
      d ∈ (presentation P j).offer e (rank j + 1) := by
    intro _ _ d offered
    obtain ⟨valid, concl⟩ := trees_sound P offered
    change d ∈ trees P (rank j + 1) (rank j + 1) j
    have low : height d ≤ rank j + 1 := concl ▸ height_le_of_rank rank descends d valid
    have member := mem_trees P (size := rank j + 1) d (rank j + 1) valid
      (listed_of_exact P exact d valid (rank j + 1)) low
    rwa [concl] at member
  obtain ⟨r, closed⟩ := (presentation P j).closed_of_finite covers [()] (fun _ => List.mem_singleton.mpr rfl)
    (rank j + 1) bounded
  exact ⟨r, fun c late => Cursor.exhausts_of_closed closed c late⟩

end Instances

/-! ## Examples -/

namespace Examples

/-! ### Four proofs of a word -/

namespace Words

open Derivations.Examples (Kind kinds unary Site rule language goal)
open PresentationSearch.Examples (nodes frame point name Point)

local instance : DecidableEq Site := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

local instance : DecidableEq (Judgment kinds (frame 0)) := PresentationSearch.judgmentEq kinds (frame 0)

local instance : DecidableEq (Choice language (frame 0)) := by
  let pack : Choice language (frame 0) →
      (Σ site : Site, Assignment (language.rule site).frame.arity (frame 0).arity) := fun r => ⟨r.site, r.values⟩
  have inj : Function.Injective pack := by
    rintro ⟨s, v⟩ ⟨s', v'⟩ same
    cases same
    rfl
  have each : ∀ site : Site, DecidableEq (Assignment (language.rule site).frame.arity (frame 0).arity) := by
    intro site
    cases site
    · change DecidableEq ((i : Fin 0) → point 0)
      infer_instance
    · change DecidableEq ((i : Fin 0) → point 0)
      infer_instance
    · change DecidableEq ((i : Fin 1) → point 0)
      infer_instance
  letI := each
  exact inj.decidableEq

def first : Choice language (frame 0) := ⟨.first, fun i => Fin.elim0 i⟩
def second : Choice language (frame 0) := ⟨.second, fun i => Fin.elim0 i⟩
def twiceAt (p : Point) : Choice language (frame 0) := ⟨.twice, fun _ => name p⟩

/-- Every instance, generated by the sort of its assignment: no input, or one point. -/
def every : List (Choice language (frame 0)) := [first, second] ++ [Point.a, .b, .c, .d].map twiceAt

theorem point_named (t : point 0) : ∃ p, t = name p := by
  cases t with
  | var v => nomatch v
  | op o args =>
      cases o with
      | inl p =>
          cases args
          exact ⟨p, rfl⟩
      | inr o => exact Fin.elim0 o.key

theorem every_lists (r : Choice language (frame 0)) : r ∈ every := by
  obtain ⟨site, values⟩ := r
  cases site with
  | first =>
      have : values = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      subst this
      exact List.mem_append_left _ List.mem_cons_self
  | second =>
      have : values = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      subst this
      exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  | twice =>
      obtain ⟨p, named⟩ := point_named (values (0 : Fin 1))
      have : values = fun _ => name p := funext fun i => match i with
        | ⟨0, _⟩ => named
      subst this
      exact List.mem_append_right _ (List.mem_map.mpr ⟨p, by cases p <;> simp, rfl⟩)

/-- The instances concluding a judgment: the listed instances with that conclusion. -/
def provider : Provider language (frame 0) where
  instances j _ := every.filter fun r => decide (r.conclusion = j)
  concludes _ _ _ member := of_decide_eq_true (List.mem_filter.mp member).2
  lists r := ⟨0, fun _ _ => List.mem_filter.mpr ⟨every_lists r, decide_eq_true rfl⟩⟩

theorem exact (r : Choice language (frame 0)) (n : Nat) : r ∈ provider.instances r.conclusion n :=
  List.mem_filter.mpr ⟨every_lists r, decide_eq_true rfl⟩

def rank (j : Judgment kinds (frame 0)) : Nat := match j.head with
  | .letter => 0
  | .word => 1

theorem descends (r : Choice language (frame 0)) : ∀ p ∈ r.premises, rank p < rank r.conclusion := by
  obtain ⟨site, values⟩ := r
  cases site with
  | first => simp [Choice.premises, language, rule]
  | second => simp [Choice.premises, language, rule]
  | twice =>
      intro p member
      simp only [Choice.premises, language, rule, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false, or_self] at member
      subst member
      exact Nat.zero_lt_one

abbrev Answers := Cursor (batchOf (presentation provider goal) (Schedule.sequential ()))

/-- **Four proofs, each once, at the third round; nothing before.** Proofs citing the two
letter rules in either order are distinct. -/
theorem four_proofs :
    (Cursor.start.resume 2 : Answers).published = [] ∧ (Cursor.start.resume 3 : Answers).published.length = 4 := by
  decide +kernel

/-- **The third round has published every proof of the word.** -/
theorem exhausted : (Cursor.start.resume 3 : Answers).Exhausts (Proves language (frame 0) goal) :=
  exhausts_of_rank provider exact rank descends goal _
    (by simp [Cursor.round_resume, Cursor.start, rank, goal, unary])

/-- **A bounded miss.** Two rounds publish nothing although the word has proofs. -/
theorem miss : ¬ (Cursor.start.resume 2 : Answers).Exhausts (Proves language (frame 0) goal) := by
  intro all
  obtain ⟨d, member⟩ : ∃ d, d ∈ (Cursor.start.resume 3 : Answers).published :=
    List.exists_mem_of_length_pos (by rw [four_proofs.2]; decide)
  have published := all d ((presentation provider goal).published_valid _ _ member)
  rw [four_proofs.1] at published
  exact List.not_mem_nil published

end Words

/-! ### An input occurring only in premises, and an unknown function -/

namespace Points

open Mettapedia.OSLF.Binding (Term Args Var)
open Assignments (points heads Head plain binary pt seen picked reached edge unknown var rule language closed)

local instance : ∀ t, DecidableEq (points.Op t) := fun _ => inferInstanceAs (DecidableEq Bool)
local instance : DecidableEq points.Srt := inferInstanceAs (DecidableEq Unit)
local instance : DecidableEq (Judgment heads closed) := PresentationSearch.judgmentEq heads closed

/-- A closed point. -/
abbrev Point := Term (Mettapedia.OSLF.Binding.ContextualFamily.signature points closed.arity) [] ()

/-- A point over the two arguments of the unknown function. -/
abbrev Body := Term (Mettapedia.OSLF.Binding.ContextualFamily.signature points closed.arity) [(), ()] ()

local instance : DecidableEq (Choice language closed) := by
  let pack : Choice language closed →
      (Σ site : Fin 4, Assignment (language.rule site).frame.arity closed.arity) := fun r => ⟨r.site, r.values⟩
  have inj : Function.Injective pack := by
    rintro ⟨s, v⟩ ⟨s', v'⟩ same
    cases same
    rfl
  have each : ∀ site : Fin 4, DecidableEq (Assignment (language.rule site).frame.arity closed.arity) := by
    intro site
    match site with
    | ⟨0, _⟩ =>
        change DecidableEq ((i : Fin 0) → Point)
        infer_instance
    | ⟨1, _⟩ =>
        change DecidableEq ((i : Fin 0) → Point)
        infer_instance
    | ⟨2, _⟩ =>
        change DecidableEq ((i : Fin 1) → Body)
        infer_instance
    | ⟨3, _⟩ =>
        change DecidableEq ((i : Fin 2) → Point)
        infer_instance
  letI := each
  exact inj.decidableEq

theorem closed_point (t : Point) : t = pt false ∨ t = pt true := by
  cases t with
  | var v => nomatch v
  | op o args =>
      cases o with
      | inl b =>
          cases args
          cases b
          · exact .inl rfl
          · exact .inr rfl
      | inr o => exact Fin.elim0 o.key

/-- The bodies of the unknown function: a projection or a constant. -/
def bodies : List Body := [.var .zero, .var (.succ .zero), .op (.inl false) .nil, .op (.inl true) .nil]

theorem body_listed (t : Body) : t ∈ bodies := by
  cases t with
  | var v =>
      cases v with
      | zero => simp [bodies]
      | succ v =>
          cases v with
          | zero => simp [bodies]
          | succ v => nomatch v
  | op o args =>
      cases o with
      | inl b =>
          cases args
          cases b <;> simp [bodies]
      | inr o => exact Fin.elim0 o.key

def seenFact : Choice language closed := ⟨(0 : Fin 4), fun x => Fin.elim0 x⟩
def edgeFact : Choice language closed := ⟨(1 : Fin 4), fun x => Fin.elim0 x⟩
def chooseBy (t : Body) : Choice language closed := ⟨(2 : Fin 4), fun _ => t⟩

def relayValues (x m : Bool) : Assignment (plain 2).arity closed.arity :=
  fun (i : Fin 2) => if i = 0 then pt x else pt m

def relayAt (x m : Bool) : Choice language closed := ⟨(3 : Fin 4), relayValues x m⟩

/-- Every instance, generated by the sorts of its inputs. -/
def every : List (Choice language closed) :=
  [seenFact, edgeFact] ++ bodies.map chooseBy ++
    [relayAt false false, relayAt false true, relayAt true false, relayAt true true]

theorem every_lists (r : Choice language closed) : r ∈ every := by
  obtain ⟨site, values⟩ := r
  match site, values with
  | ⟨0, _⟩, values =>
      have : values = fun x => Fin.elim0 x := funext fun x => Fin.elim0 x
      subst this
      exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  | ⟨1, _⟩, values =>
      have : values = fun x => Fin.elim0 x := funext fun x => Fin.elim0 x
      subst this
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  | ⟨2, _⟩, values =>
      have : values = fun _ => values (⟨0, by omega⟩ : Fin 1) := funext fun x => match x with
        | ⟨0, _⟩ => rfl
      rw [this]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, body_listed _, rfl⟩))
  | ⟨3, _⟩, values =>
      have shape : ∀ x m : Bool, values (0 : Fin 2) = pt x → values (1 : Fin 2) = pt m →
          values = relayValues x m := fun x m first second => funext fun i => match i with
        | ⟨0, _⟩ => first
        | ⟨1, _⟩ => second
      have listed : ∀ x m : Bool, relayAt x m ∈ every := by
        intro x m
        exact List.mem_append_right _ (by cases x <;> cases m <;> decide)
      rcases closed_point (values (0 : Fin 2)) with first | first <;>
        rcases closed_point (values (1 : Fin 2)) with second | second
      · rw [shape _ _ first second]; exact listed false false
      · rw [shape _ _ first second]; exact listed false true
      · rw [shape _ _ first second]; exact listed true false
      · rw [shape _ _ first second]; exact listed true true

def provider : Provider language closed where
  instances j _ := every.filter fun r => decide (r.conclusion = j)
  concludes _ _ _ member := of_decide_eq_true (List.mem_filter.mp member).2
  lists r := ⟨0, fun _ _ => List.mem_filter.mpr ⟨every_lists r, decide_eq_true rfl⟩⟩

theorem exact (r : Choice language closed) (n : Nat) : r ∈ provider.instances r.conclusion n :=
  List.mem_filter.mpr ⟨every_lists r, decide_eq_true rfl⟩

def rank (j : Judgment heads closed) : Nat := match j.head with
  | .seen => 0
  | .edge => 0
  | .picked => 1
  | .reached => 1

theorem descends (r : Choice language closed) : ∀ p ∈ r.premises, rank p < rank r.conclusion := by
  obtain ⟨site, values⟩ := r
  match site, values with
  | ⟨0, _⟩, _ => simp [Choice.premises, language, rule]
  | ⟨1, _⟩, _ => simp [Choice.premises, language, rule]
  | ⟨2, _⟩, values =>
      intro p member
      simp only [Choice.premises, language, rule, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at member
      subst member
      exact Nat.zero_lt_one
  | ⟨3, _⟩, values =>
      intro p member
      simp only [Choice.premises, language, rule, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact Nat.zero_lt_one

abbrev Answers (j : Judgment heads closed) :=
  Cursor (batchOf (presentation provider j) (Schedule.sequential ()))

/-- **One proof of `reached(b)`**, through the input `m := a` that occurs only in premises. The
complete supply decodes this instance at infinitely many positions; here its proof is published
once, and the third round has published every proof. -/
theorem relay_one_proof :
    (Cursor.start.resume 3 : Answers (reached (pt true))).published.length = 1 ∧
      (Cursor.start.resume 3 : Answers (reached (pt true))).Exhausts (Proves language closed (reached (pt true))) :=
  ⟨by decide +kernel, exhausts_of_rank provider exact rank descends _ _ (by
    simp [Cursor.round_resume, Cursor.start, rank, reached])⟩

/-- The instance at the root of a proof. -/
def root : Proof language closed → Choice language closed
  | .node _ r _ _ => r

/-- **The unknown function.** The first projection and the constant `a` give the same premise
`seen(a)`. The projection is the only proof of `picked(b)` and the constant the only proof of
`picked(a)`; the third round has published each. -/
theorem unknown_separates :
    (Cursor.start.resume 3 : Answers (picked (pt true))).published.map root = [chooseBy (.var .zero)] ∧
      (Cursor.start.resume 3 : Answers (picked (pt false))).published.map root =
        [chooseBy (.op (.inl false) .nil)] ∧
      (Cursor.start.resume 3 : Answers (picked (pt true))).Exhausts (Proves language closed (picked (pt true))) ∧
      (Cursor.start.resume 3 : Answers (picked (pt false))).Exhausts (Proves language closed (picked (pt false))) :=
  ⟨by decide +kernel, by decide +kernel,
    exhausts_of_rank provider exact rank descends _ _ (by simp [Cursor.round_resume, Cursor.start, rank, picked]),
    exhausts_of_rank provider exact rank descends _ _ (by simp [Cursor.round_resume, Cursor.start, rank, picked])⟩

end Points

/-! ### A divergent first alternative -/

namespace Loop

open PresentationSearch.Examples (nodes frame)
open Mettapedia.GSLT.Compilation.Hosting.Premises (ContextualInference)

inductive Head where | goal deriving DecidableEq

abbrev heads : Head → List (Ctx nodes × nodes.Srt) := fun _ => []

def goal {n : Nat} : Judgment heads (frame n) := ⟨.goal, [], .nil⟩

/-- `loop` derives the goal from itself and is listed first; `stop` derives it outright. -/
inductive Site where | loop | stop deriving DecidableEq

def rule : Site → ContextualInference (S := nodes) heads
  | .loop => ⟨frame 0, [goal], goal⟩
  | .stop => ⟨frame 0, [], goal⟩

def language : Mettapedia.GSLT.Compilation.Correctness.Presentation (S := nodes) heads := ⟨Site, rule⟩

local instance : DecidableEq (Judgment heads (frame 0)) := PresentationSearch.judgmentEq heads (frame 0)

local instance : DecidableEq (Choice language (frame 0)) := by
  let pack : Choice language (frame 0) →
      (Σ site : Site, Assignment (language.rule site).frame.arity (frame 0).arity) := fun r => ⟨r.site, r.values⟩
  have inj : Function.Injective pack := by
    rintro ⟨s, v⟩ ⟨s', v'⟩ same
    cases same
    rfl
  have each : ∀ site : Site, DecidableEq (Assignment (language.rule site).frame.arity (frame 0).arity) := by
    intro site
    cases site
    · change DecidableEq ((i : Fin 0) → PresentationSearch.Examples.point 0)
      infer_instance
    · change DecidableEq ((i : Fin 0) → PresentationSearch.Examples.point 0)
      infer_instance
  letI := each
  exact inj.decidableEq

def loopChoice : Choice language (frame 0) := ⟨.loop, fun i => Fin.elim0 i⟩
def stopChoice : Choice language (frame 0) := ⟨.stop, fun i => Fin.elim0 i⟩

/-- The divergent alternative first. -/
def every : List (Choice language (frame 0)) := [loopChoice, stopChoice]

theorem every_lists (r : Choice language (frame 0)) : r ∈ every := by
  obtain ⟨site, values⟩ := r
  cases site with
  | loop =>
      have : values = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      subst this
      exact List.mem_cons_self
  | stop =>
      have : values = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      subst this
      exact List.mem_cons_of_mem _ List.mem_cons_self

def provider : Provider language (frame 0) where
  instances j _ := every.filter fun r => decide (r.conclusion = j)
  concludes _ _ _ member := of_decide_eq_true (List.mem_filter.mp member).2
  lists r := ⟨0, fun _ _ => List.mem_filter.mpr ⟨every_lists r, decide_eq_true rfl⟩⟩

/-- `stop`, under `k` uses of `loop`. -/
def loops : Nat → Proof language (frame 0)
  | 0 => .node goal stopChoice 0 Fin.elim0
  | k + 1 => .node goal loopChoice 1 fun _ => loops k

theorem loops_concl (k : Nat) : (loops k).concl = goal := by
  cases k <;> rfl

theorem loops_proves : ∀ k, Proves language (frame 0) goal (loops k)
  | 0 => ⟨valid_node.mpr ⟨by decide, by decide, fun i => i.elim0⟩, rfl⟩
  | k + 1 => by
      refine ⟨valid_node.mpr ⟨?_, by decide, fun _ => (loops_proves k).1⟩, rfl⟩
      rw [show (fun _ : Fin 1 => (loops k).concl) = fun _ => goal from funext fun _ => loops_concl k]
      decide

theorem loops_injective : Function.Injective loops := by
  intro k
  induction k with
  | zero =>
      intro m same
      cases m with
      | zero => rfl
      | succ m => simp [loops] at same
  | succ k ih =>
      intro m same
      cases m with
      | zero => simp [loops] at same
      | succ m =>
          simp only [loops, Derivation.node.injEq, true_and, heq_eq_eq] at same
          exact congrArg Nat.succ (ih (congrFun same 0))

abbrev Answers := Cursor (batchOf (presentation provider goal) (Schedule.sequential ()))

/-- **The terminating alternative is found although the divergent one is listed first**, and each
later round adds the next longer proof. -/
theorem stop_found :
    (Cursor.start.resume 2 : Answers).published = [loops 0] ∧
      (Cursor.start.resume 4 : Answers).published = [loops 0, loops 1, loops 2] := by
  decide +kernel

/-- **No round exhausts the goal**: it has infinitely many proofs. -/
theorem never_exhausted (c : Answers) : ¬ c.Exhausts (Proves language (frame 0) goal) :=
  Conversions.not_exhausts loops loops_injective loops_proves c

end Loop

end Examples

#print axioms derives_iff
#print axioms proves_holds
#print axioms exists_proof
#print axioms relabel_same
#print axioms relabel_proves
#print axioms relabel_of_proves
#print axioms relabel_onto
#print axioms trees_sound
#print axioms mem_trees
#print axioms presentation
#print axioms exhausts_of_rank
#print axioms eventually
#print axioms Examples.Words.four_proofs
#print axioms Examples.Words.exhausted
#print axioms Examples.Words.miss
#print axioms Examples.Points.relay_one_proof
#print axioms Examples.Points.unknown_separates
#print axioms closed_of_rank
#print axioms Examples.Loop.stop_found
#print axioms Examples.Loop.never_exhausted

end Mettapedia.GSLT.Control.ResumableSearch.Instances
