module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Criteria
public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoInstance

/-!
# Absence at a bag reaction

The selected rows and the frame together are the input to an absence test.
The test holds for every instantiation compatible with the selected rows.
Unknowns have their native arities and stand for terms in their own parameter
contexts. When the takes determine a test, one such instantiation suffices.

The translation adds one negative predicate check per pattern to the ordinary
take/make rule. It keeps the opening, occurrences and result. The public
observation is the multiset of member classes reached by a single firing.
All members must be exposed before the firing. The treatment of a nested bag
as a single row would hide its contents from the check.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.WholeBagAbsence

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface.Frames (Frame)

variable {S : Signature} (P : Presentation S) (x : Reaction S P.former.proc)

/-- Patterns use precisely the declaration frame of the reaction. -/
abbrev Tests := List (Term (signature S x.frame.arity) [] P.former.proc)

variable (tests : Tests P x)

/-- No pattern can match a member under any grounding giving the same takes.
This quantifies over instantiations of the terms, including any test-local unknowns. -/
def Clear (h : Grounding S x.frame) (m : Multiset P.MemberClass) : Prop :=
  ∀ g : Grounding S x.frame,
    (∀ t ∈ x.take, P.Similar (instantiate g t) (instantiate h t)) →
    ∀ q ∈ tests, P.classOf (instantiate g q) ∉ m

/-- The source rule at the root of a bag, with the remaining members carried
unchanged. The guard sees the pre-state. -/
def Reacts (m n : Multiset P.MemberClass) : Prop :=
  ∃ (h : Grounding S x.frame) (rest : Multiset P.MemberClass),
    m = P.takenClasses x h + rest ∧ n = P.madeSoup x h + rest ∧ Clear P x tests h m

theorem clear_add (h : Grounding S x.frame) (m n : Multiset P.MemberClass) :
    Clear P x tests h (m + n) ↔ Clear P x tests h m ∧ Clear P x tests h n := by
  constructor
  · intro ok
    exact ⟨fun g same q mem hit => ok g same q mem (Multiset.mem_add.mpr (.inl hit)),
      fun g same q mem hit => ok g same q mem (Multiset.mem_add.mpr (.inr hit))⟩
  · rintro ⟨left, right⟩ g same q mem hit
    exact (Multiset.mem_add.mp hit).elim (left g same q mem) (right g same q mem)

/-- If the positive observations fix all tests, their values on the chosen
match are enough. -/
theorem clear_of_determined (determined : P.Determines {x with make := tests})
    (h : Grounding S x.frame) (m : Multiset P.MemberClass) :
    Clear P x tests h m ↔ ∀ q ∈ tests, P.classOf (instantiate h q) ∉ m := by
  constructor
  · exact fun ok => ok h (fun _ _ => P.similar_refl _)
  · intro ok g same q mem
    rw [P.classOf_eq_iff.mpr (determined g h same q mem)]
    exact ok q mem

theorem clear_of_rigid (syntactic : P.similarity.Syntactic)
    (bound : ∀ q ∈ tests, ∀ i ∈ mentioned q, ∃ t ∈ x.take, i ∈ rigidUnknowns t)
    (h : Grounding S x.frame) (m : Multiset P.MemberClass) :
    Clear P x tests h m ↔ ∀ q ∈ tests, P.classOf (instantiate h q) ∉ m :=
  clear_of_determined P x tests (P.determines_of_rigid syntactic _ bound) h m

/-- Ordinary closure under adding a frame to both ends of a step. -/
def Beside {A : Type} (R : Multiset A → Multiset A → Prop) (m n : Multiset A) : Prop :=
  ∃ a b rest, R a b ∧ m = a + rest ∧ n = b + rest

/-- Closing the guarded rule under arbitrary frames would check absence on
the takes alone. Every blocker outside them could be put in the frame. -/
theorem beside_iff (m n : Multiset P.MemberClass) :
    Beside (Reacts P x tests) m n ↔
      ∃ (h : Grounding S x.frame) (rest : Multiset P.MemberClass),
        m = P.takenClasses x h + rest ∧ n = P.madeSoup x h + rest ∧
        Clear P x tests h (P.takenClasses x h) := by
  constructor
  · rintro ⟨a, b, extra, ⟨h, rest, rfl, rfl, ok⟩, rfl, rfl⟩
    exact ⟨h, rest + extra, add_assoc .., add_assoc .., ((clear_add P x tests h _ _).mp ok).1⟩
  · rintro ⟨h, rest, rfl, rfl, ok⟩
    exact ⟨_, _, rest, ⟨h, 0, (add_zero _).symm, (add_zero _).symm, ok⟩, rfl, rfl⟩

/-- A guard that always denotes one class vetoes the entire reaction when
that class is present. Every other member passes through without a case split. -/
theorem fixed_iff (q : Term (signature S x.frame.arity) [] P.former.proc)
    (blocker : P.MemberClass)
    (fixed : ∀ h : Grounding S x.frame, P.classOf (instantiate h q) = blocker)
    (m n : Multiset P.MemberClass) :
    Reacts P x [q] m n ↔ blocker ∉ m ∧ Reacts P x [] m n := by
  constructor
  · rintro ⟨h, rest, before, after, ok⟩
    have miss := ok h (fun _ _ => P.similar_refl _) q List.mem_cons_self
    rw [fixed] at miss
    exact ⟨miss, h, rest, before, after, fun _ _ _ mem => nomatch mem⟩
  · rintro ⟨miss, h, rest, before, after, _⟩
    refine ⟨h, rest, before, after, fun g _ t mem => ?_⟩
    rwa [List.mem_singleton.mp mem, fixed]

/-- A test on a taken row never passes. Testing only the remainder would
lose this conflict. -/
theorem take_blocks {q : Term (signature S x.frame.arity) [] P.former.proc}
    (taken : q ∈ x.take) (tested : q ∈ tests) (m n : Multiset P.MemberClass) :
    ¬ Reacts P x tests m n := by
  rintro ⟨h, rest, rfl, _, ok⟩
  apply ok h (fun _ _ => P.similar_refl _) q tested
  exact Multiset.mem_add.mpr (.inl (Multiset.mem_coe.mpr (List.mem_map.mpr ⟨q, taken, rfl⟩)))

/-- Compilation changes only the checks. -/
abbrev rule : RuleSyntax.Rule (RuleSyntax.Contextual.Terms S) :=
  { P.former.reactionRule x with
    body := { (P.former.reactionRule x).body with
      checks := tests.map fun q => .predicate .none (P.former.obs q) } }

abbrev program : RuleSyntax.Program (RuleSyntax.Contextual.Terms S) := {rule P x tests}

/-- All the choices in a firing of this site, shared across changes of the
guard. The opening need not be the canonical one. -/
structure Choice (s : SoupState S) where
  extension : Frame S
  opening : Assignment x.frame.arity (RuleSyntax.Contextual.extend S s.frame extension).arity
  selection : Selection ℕ
  seen : List (Finset ℕ)

variable {P x} {s : SoupState S} {value : ℕ → ClosedTerm S P.former.proc}

namespace Choice

variable (c : Choice P x s)

abbrev firing (tests : Tests P x) : SoupFiring (program P x tests) s :=
  ⟨rule P x tests, ⟨PUnit.unit, rfl⟩, c.extension, c.opening, c.selection, c.seen⟩

/-- Admission can change while the result of a fixed choice stays the same. -/
theorem result_eq :
    (c.firing tests).result (knowledgeOf P.similarity) s =
      (c.firing []).result (knowledgeOf P.similarity) s := rfl

theorem erase (admitted : (c.firing tests).Admits (knowledgeOf P.similarity) s) :
    (c.firing []).Admits (knowledgeOf P.similarity) s := by
  obtain ⟨⟨fresh, shapes⟩, enabled, solvable, _⟩ := admitted
  refine ⟨⟨?_, shapes⟩, enabled, solvable, ?_⟩
  · intro B g h
    obtain ⟨u, old, locals⟩ := fresh B g h
    refine ⟨u, old, fun t mem => locals t ?_⟩
    simp only [firing, rule, BagFormer.reactionRule, RuleSyntax.Rule.terms,
      List.mem_append, List.map_nil, List.flatMap_nil, List.not_mem_nil, or_false] at mem ⊢
    exact mem.imp_left Or.inl
  · intro _ _ _
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

/-- Checks are evaluated on every present row, before any takes. -/
theorem holds_iff {B : Frame S}
    (σ : Assignment (RuleSyntax.Contextual.extend S s.frame c.extension).arity B.arity) :
    (c.firing tests).Holds (knowledgeOf P.similarity) s σ ↔
      ∀ q ∈ tests, ∀ o ∈ s.present,
        ¬ (knowledgeOf P.similarity).E (a := B)
          (instantiateObservation σ (instantiateObservation c.opening (P.former.obs q)))
          (instantiateObservation σ ((c.firing tests).row (knowledgeOf P.similarity) s o)) := by
  have checks : ((c.firing tests).opened (knowledgeOf P.similarity)).checks =
      tests.map (fun q => Check.predicate .none (instantiateObservation c.opening (P.former.obs q))) := by
    rw [show ((c.firing tests).opened (knowledgeOf P.similarity)).checks =
      (tests.map (fun q => Check.predicate .none (P.former.obs q))).map
        (Check.map (instantiateObservation c.opening)) from rfl, List.map_map]
    rfl
  unfold RuleSyntax.Firing.Holds
  erw [checks, List.forall_mem_map]
  exact ⟨And.left, fun h => ⟨h, fun _ bad => nomatch bad⟩⟩

/-- A solution of the matching equations restricts to a grounding that
agrees with any other reading of the same selected occurrences. -/
theorem agrees (reads : P.Reads s value)
    (present : ∀ o ∈ c.selection.taken, o ∈ s.present)
    {h : Grounding S x.frame}
    (pairs : List.Forall₂ (fun t o => P.Similar (instantiate h t) (value o))
      x.take c.selection.taken)
    {g : Grounding S (firingFrame (c.firing []))}
    (solved : P.similarity.Solves g ((c.firing []).information (knowledgeOf P.similarity) s)) :
    ∀ t ∈ x.take, P.Similar (instantiate (Assignment.compose g c.opening) t) (instantiate h t) := by
  intro t inside
  obtain ⟨len, matched⟩ := List.forall₂_iff_zip.mp pairs
  obtain ⟨o, pair⟩ := exists_zip_of_mem_left (Nat.le_of_eq len) t inside
  have old := reads.determined _ (ground_knowledge P.similarity (c.firing []) solved) o
    (present o (List.of_mem_zip pair).2)
  have take := ground_take P.similarity (c.firing []) solved (p := P.former.obs t) (o := o) (by
    show ((knowledgeOf P.similarity).act c.opening (P.former.obs t), o) ∈
      ((x.take.map P.former.obs).map ((knowledgeOf P.similarity).act c.opening)).zip c.selection.taken
    rw [List.map_map, List.zip_map_left]
    exact List.mem_map.mpr ⟨(t, o), pair, rfl⟩)
  exact P.similarity.equivalence.trans (P.similarity.equivalence.trans take old) (matched pair).symm

/-- Every model of the firing can be grounded. If an opened check failed in
that model its row would still match there after grounding. -/
theorem admitted_of_clear (inhabited : ∀ t : S.Srt, Nonempty (ClosedTerm S t))
    (reads : P.Reads s value)
    (fresh : (c.firing tests).Fresh (knowledgeOf P.similarity) s)
    (bare : (c.firing []).Admits (knowledgeOf P.similarity) s)
    {h : Grounding S x.frame}
    (pairs : List.Forall₂ (fun t o => P.Similar (instantiate h t) (value o))
      x.take c.selection.taken)
    (clear : Clear P x tests h (s.present.val.map fun o => P.classOf (value o))) :
    (c.firing tests).Admits (knowledgeOf P.similarity) s := by
  have present : ∀ o ∈ c.selection.taken, o ∈ s.present := fun o mem =>
    bare.2.1.taken_subset (by simpa [firing, Selection.commit] using mem)
  refine ⟨⟨fresh, bare.1.2⟩, bare.2.1, bare.2.2.1, ?_⟩
  intro B σ models
  apply (c.holds_iff tests σ).mpr
  intro q inside o seen equal
  let u := someGrounding inhabited B
  have solved := P.similarity.solves_of_models models u
  have obs := reads.determined _ (ground_knowledge P.similarity (c.firing []) solved) o seen
  apply clear _ (c.agrees reads present pairs solved) q inside
  refine Multiset.mem_map.mpr ⟨o, seen, P.classOf_eq_iff.mpr ?_⟩
  have eq := equal u
  change P.similarity.similar
    (instantiateObservation u (instantiateObservation σ (instantiateObservation c.opening (P.former.obs q))))
    (instantiateObservation u (instantiateObservation σ
      (instantiateObservation (firingWeakening (c.firing [])) (s.label o)))) at eq
  erw [instantiateObservation_comp, instantiateObservation_comp, instantiateObservation_comp,
    instantiateObservation_comp] at eq
  exact P.similarity.equivalence.symm (P.similarity.equivalence.trans eq obs)

theorem ground_eq_iff (K : Similarity S) {v w : Observation S (noUnknowns S)} :
    (knowledgeOf K).E (a := groundFrame S) v w ↔ K.similar v w := by
  constructor
  · intro eq
    have same := eq (generator (noUnknowns S))
    rw [instantiateObservation_closed, instantiateObservation_closed] at same
    exact same
  · intro same g
    rw [instantiateObservation_closed, instantiateObservation_closed]
    exact same

/-- Freshness lets *every* compatible grounding participate in the check.
In particular, choosing a convenient value for an unbound test parameter
cannot hide a counterexample. -/
theorem clear_of_admitted (reads : P.Reads s value)
    (admitted : (c.firing tests).Admits (knowledgeOf P.similarity) s)
    {h : Grounding S x.frame}
    (pairs : List.Forall₂ (fun t o => P.Similar (instantiate h t) (value o))
      x.take c.selection.taken) :
    Clear P x tests h (s.present.val.map fun o => P.classOf (value o)) := by
  intro g same q inside hit
  obtain ⟨o, seen, equal⟩ := Multiset.mem_map.mp hit
  obtain ⟨g₀, known⟩ := reads.solvable
  obtain ⟨u, old, opened⟩ := admitted.1.1 (groundFrame S) g₀ g
  let f := c.firing tests
  have stateAt (p) (used : s.Mentions p) :
      P.similarity.similar
        (instantiateObservation u (instantiateObservation (firingWeakening f) p))
        (instantiateObservation g₀ p) :=
    (ground_eq_iff P.similarity).mp (old p used)
  have ruleAt (p) (used : p ∈ f.rule.terms) :
      P.similarity.similar (instantiateObservation u (instantiateObservation c.opening p))
        (instantiateObservation g p) :=
    (ground_eq_iff P.similarity).mp (opened p used)
  have labelAt (i) (mem : i ∈ s.present) : P.similarity.similar
      (instantiateObservation u (f.row (knowledgeOf P.similarity) s i)) (P.former.obs (value i)) :=
    P.similarity.equivalence.trans (stateAt _ (.inr (.inr ⟨i, mem, rfl⟩)))
      (reads.determined g₀ known i mem)
  have solved : P.similarity.Solves u (f.information (knowledgeOf P.similarity) s) := by
    intro e mem
    unfold RuleSyntax.Firing.information at mem
    rcases List.mem_append.mp mem with mem | tell
    case inr => exact nomatch tell
    rcases List.mem_append.mp mem with mem | read
    case inr => exact nomatch read
    rcases List.mem_append.mp mem with prev | take
    · obtain ⟨r, belongs, rfl⟩ := List.mem_map.mp prev
      exact P.similarity.equivalence.trans
        (stateAt r.1 (.inl (List.mem_map.mpr ⟨r, belongs, rfl⟩)))
        (P.similarity.equivalence.trans (known r belongs) (P.similarity.equivalence.symm
          (stateAt r.2 (.inr (.inl (List.mem_map.mpr ⟨r, belongs, rfl⟩))))))
    · unfold RuleSyntax.Firing.matching at take
      rw [← List.map_uncurry_zip_eq_zipWith] at take
      obtain ⟨⟨p, i⟩, pair, rfl⟩ := List.mem_map.mp take
      change (p, i) ∈ ((x.take.map P.former.obs).map (instantiateObservation c.opening)).zip
        c.selection.taken at pair
      rw [List.map_map, List.zip_map_left] at pair
      obtain ⟨⟨t, i'⟩, chosen, eq⟩ := List.mem_map.mp pair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      have mem := (List.of_mem_zip chosen).1
      have used : P.former.obs t ∈ f.rule.terms := by
        simp only [f, firing, rule, RuleSyntax.Rule.terms, List.mem_append]
        exact .inl (.inl (.inl (.inl (.inl (.inl (List.mem_map.mpr ⟨t, mem, rfl⟩))))))
      have present : i' ∈ s.present := admitted.2.1.taken_subset
        (by simpa [firing, Selection.commit] using (List.of_mem_zip chosen).2)
      have matched := (same t mem).trans ((List.forall₂_iff_zip.mp pairs).2 chosen)
      exact P.similarity.equivalence.trans (ruleAt _ used)
        (P.similarity.equivalence.trans matched (P.similarity.equivalence.symm (labelAt i' present)))
  have holds := admitted.2.2.2 (groundFrame S) u (P.similarity.models_of_solves solved)
  apply (c.holds_iff tests u).mp holds q inside o seen
  have used : P.former.obs q ∈ f.rule.terms := by
    simp only [f, firing, rule, RuleSyntax.Rule.terms, List.mem_append]
    exact .inl (.inl (.inr (List.mem_flatMap.mpr
      ⟨_, List.mem_map.mpr ⟨q, inside, rfl⟩, List.mem_singleton_self _⟩)))
  exact (ground_eq_iff P.similarity).mpr (P.similarity.equivalence.trans (ruleAt _ used)
    (P.similarity.equivalence.symm (P.similarity.equivalence.trans (labelAt o seen)
      (P.classOf_eq_iff.mp equal))))

end Choice

/-- A guard is sound at a state where each physical row is one member of
the source multiset. The sums here also describe the residual frame. -/
theorem exposed_sum (value : ℕ → ClosedTerm S P.former.proc)
    {present : Finset ℕ} (exposed : ∀ o ∈ present, P.former.IsMember (value o))
    (D : Finset ℕ) (inside : D ⊆ present) :
    ∑ o ∈ D, P.soup (value o) = D.val.map fun o => P.classOf (value o) :=
  (Finset.sum_congr rfl fun o mem => P.soup_of_isMember (exposed o (inside mem))).trans
    (sum_singleton _ D)

/-- The observed successor of one firing of the compiled rule. -/
def Fires (s : SoupState S) (out : Multiset P.MemberClass) : Prop :=
  ∃ f : SoupFiring (program P x tests) s, f.Admits (knowledgeOf P.similarity) s ∧
    P.Holds (f.result (knowledgeOf P.similarity) s) out

/-- Every admitted firing, including one with a noncanonical fresh opening,
is authorized by a whole-bag reaction. -/
theorem reacts_of_fires (ok : P.Admissible) (listed : x ∈ P.reactions)
    (reads : P.Reads s value) (exposed : ∀ o ∈ s.present, P.former.IsMember (value o))
    {out : Multiset P.MemberClass} (fire : Fires tests s out) :
    Reacts P x tests (s.present.val.map fun o => P.classOf (value o)) out := by
  obtain ⟨⟨r, site, ext, opening, sel, seen⟩, admitted, final⟩ := fire
  have hr : r = rule P x tests := site.property.symm
  subst hr
  let c : Choice P x s := ⟨ext, opening, sel, seen⟩
  have checked : (c.firing tests).Admits (knowledgeOf P.similarity) s := admitted
  obtain ⟨h, value', pairs, reads', before, after⟩ :=
    ok.reaction_result reads (c.firing []) listed rfl (c.erase tests checked)
  exact ⟨h, _, (exposed_sum value exposed _ (Finset.Subset.refl _)).symm.trans before,
    ok.holds_unique final ⟨value', reads', after⟩, c.clear_of_admitted tests reads checked pairs⟩

/-- Every source match lifts to a canonical firing. Equal labels can be
selected repeatedly only when separate occurrences are available. -/
theorem fires_of_reacts (ok : P.Admissible) (listed : x ∈ P.reactions)
    (reads : P.Reads s value) (exposed : ∀ o ∈ s.present, P.former.IsMember (value o))
    {out : Multiset P.MemberClass}
    (step : Reacts P x tests (s.present.val.map fun o => P.classOf (value o)) out) :
    Fires tests s out := by
  obtain ⟨h, rest, before, rfl, clear⟩ := step
  obtain ⟨taken, nodup, present, mapped, remaining⟩ := exists_selection
    (fun o => P.classOf (value o)) (x.take.map fun t => P.classOf (instantiate h t))
    s.present rest before
  obtain ⟨made, length, distinct, unused⟩ := exists_fresh s.present x.make.length
  have pairs : List.Forall₂ (fun t o => P.classOf (instantiate h t) = P.classOf (value o))
      x.take taken := forall₂_of_map_eq mapped.symm
  have len := (List.forall₂_iff_zip.mp pairs).1
  have matched : List.Forall₂ (fun t o => P.Similar (instantiate h t) (value o))
      x.take taken := List.forall₂_iff_zip.mpr ⟨len, fun pair =>
    P.classOf_eq_iff.mp ((List.forall₂_iff_zip.mp pairs).2 pair)⟩
  obtain ⟨g₀, known⟩ := reads.solvable
  let c : Choice P x s :=
    ⟨x.frame, RuleSyntax.Contextual.canonicalOpening S s.frame x.frame, ⟨taken, [], made⟩, []⟩
  have fresh : (c.firing tests).Fresh (knowledgeOf P.similarity) s :=
    canonical_fresh P.similarity s (rule P x tests)
      (Prog := program P x tests) ⟨PUnit.unit, rfl⟩ c.selection []
  have bare : (c.firing []).Admits (knowledgeOf P.similarity) s :=
    reactionFiring_admits P.similarity P.former x (Prog := program P x []) ⟨PUnit.unit, rfl⟩
      known h nodup present (List.forall₂_iff_zip.mpr ⟨len, fun {t o} pair =>
        P.similarity.equivalence.trans ((List.forall₂_iff_zip.mp matched).2 pair)
          (P.similarity.equivalence.symm (reads.determined g₀ known o
            (present o (List.of_mem_zip pair).2)))⟩) distinct unused length
  refine ⟨c.firing tests, c.admitted_of_clear tests ok.inhabited reads fresh bare matched clear, ?_⟩
  obtain ⟨h', value', pairs', reads', _, after⟩ :=
    ok.reaction_result reads (c.firing []) listed rfl bare
  have same : P.madeSoup x h' = P.madeSoup x h := by
    apply ok.madeSoup_eq listed
    intro t mem
    obtain ⟨o, pair⟩ := exists_zip_of_mem_left (Nat.le_of_eq len) t mem
    exact ((List.forall₂_iff_zip.mp pairs').2 pair).trans
      ((List.forall₂_iff_zip.mp matched).2 pair).symm
  refine ⟨value', reads', after.trans ?_⟩
  rw [same, exposed_sum value exposed _ Finset.sdiff_subset]
  exact congrArg (P.madeSoup x h + ·) remaining

/-- Exact one-step translation on exposed inputs. -/
theorem fires_iff_reacts (ok : P.Admissible) (listed : x ∈ P.reactions)
    (reads : P.Reads s value) (exposed : ∀ o ∈ s.present, P.former.IsMember (value o))
    (out : Multiset P.MemberClass) :
    Fires tests s out ↔ Reacts P x tests (s.present.val.map fun o => P.classOf (value o)) out :=
  ⟨reacts_of_fires tests ok listed reads exposed, fires_of_reacts tests ok listed reads exposed⟩

/-- The same result applies at any named occurrence of the rule in a larger
program. Equal rules at distinct sites keep their distinct occurrences. -/
theorem fires_at_iff {prog : RuleSyntax.Program (RuleSyntax.Contextual.Terms S)}
    (site : prog.Occurrences (rule P x tests)) (s : SoupState S) (out : Multiset P.MemberClass) :
    (∃ f : SoupFiring prog s, f.site = site.1 ∧ f.Admits (knowledgeOf P.similarity) s ∧
      P.Holds (f.result (knowledgeOf P.similarity) s) out) ↔ Fires tests s out := by
  constructor
  · rintro ⟨f, selected, ok, after⟩
    have hr : rule P x tests = f.rule :=
      site.property.symm.trans ((congrArg prog.rule selected.symm).trans f.rule_site)
    exact ⟨f.relocate ⟨PUnit.unit, hr⟩, ok, after⟩
  · rintro ⟨f, ok, after⟩
    exact ⟨f.relocate ⟨site.1, site.property.trans f.occurrence.property⟩, rfl, ok, after⟩

/-! ## Nested bags -/

/-- The structural phase has only heating and the two clearing rules. -/
abbrev structural (P : Presentation S) : Presentation S := {P with reactions := []}

theorem structural_ok (ok : P.Admissible) : (structural P).Admissible :=
  ⟨ok.inhabited, ok.members_alike, ok.weight_alike, ok.heat_determined,
    (fun _ mem => nomatch mem), (fun _ mem => nomatch mem)⟩

theorem structural_holds {m : Multiset P.MemberClass} :
    (structural P).Holds s m ↔ P.Holds s m := by
  constructor <;> rintro ⟨v, reads, eq⟩ <;> exact ⟨v, ⟨reads.solvable, reads.determined⟩, eq⟩

theorem structural_preserves (ok : P.Admissible) {m : Multiset P.MemberClass}
    (holds : P.Holds s m) {t : SoupState S}
    (path : Relation.ReflTransGen (soupTarget (structural P)).Step s t) : P.Holds t m := by
  induction path with
  | refl => exact holds
  | tail _ step ih =>
      rcases (structural_ok ok).target_step (structural_holds.mpr ih) step with same | ⟨_, react, _⟩
      · exact structural_holds.mp same.1
      · obtain ⟨_, mem, _, _⟩ := react
        exact nomatch mem

theorem ready_iff (ok : P.Admissible) (reads : P.Reads s value) :
    P.potential s = 0 ↔ ∀ o ∈ s.present, P.former.IsMember (value o) := by
  rw [ok.potential_eq reads, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  exact forall_congr' fun o => forall_congr' fun _ => P.former.weight_eq_zero_iff (value o)

/-- A sequence of structural steps, then a single guarded firing only
when no structural work remains. -/
def AfterHeating (s : SoupState S) (out : Multiset P.MemberClass) : Prop :=
  ∃ t, Relation.ReflTransGen (soupTarget (structural P)).Step s t ∧
    P.potential t = 0 ∧ Fires tests t out

/-- The structural phase can take several steps. At the observed bag it
corresponds to zero steps, and the guarded firing to one, in both directions. -/
theorem afterHeating_iff (ok : P.Admissible) (listed : x ∈ P.reactions)
    {m : Multiset P.MemberClass} (holds : P.Holds s m) (out : Multiset P.MemberClass) :
    AfterHeating tests s out ↔ Reacts P x tests m out := by
  constructor
  · rintro ⟨t, path, ready, fire⟩
    obtain ⟨v, reads, eq⟩ := structural_preserves ok holds path
    have exposed := (ready_iff ok reads).mp ready
    rw [← eq, exposed_sum v exposed _ (Finset.Subset.refl _)]
    exact reacts_of_fires tests ok listed reads exposed fire
  · intro step
    obtain ⟨t, v, path, raw, total, exposed⟩ :=
      (structural_ok ok).heats_below _ (structural_holds.mpr holds) (Nat.lt_succ_self _)
    have reads : P.Reads t v := ⟨raw.solvable, raw.determined⟩
    have done : ∀ o ∈ t.present, P.former.IsMember (v o) := exposed
    have admin : (structural P).Silent m ≤ (soupTarget (structural P)).Step := fun _ _ h => h.1
    refine ⟨t, Relation.ReflTransGen.mono admin _ _ path, (ready_iff ok reads).mpr done,
      fires_of_reacts tests ok listed reads exposed ?_⟩
    have eq := (exposed_sum (P := P) v done _ (Finset.Subset.refl _)).symm.trans total
    exact eq.symm ▸ step

/-! ## Controls on a reaction whose input binds a name and a process -/

namespace Controls

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation
  (sig G commArity commInput commOutput inputT outputT dropqT zeroT instantiate_commInput
    instantiate_commOutput)

def stop : Term (signature sig commArity) [] .pr := dropqT zeroT

def blocker : rhoTyped.MemberClass := rhoTyped.classOf (dropqT zeroT)

theorem fixed (g : Grounding sig rhoComm.frame) : rhoTyped.classOf (instantiate g stop) = blocker :=
  rfl

theorem clear_takes (h : Grounding sig rhoComm.frame) :
    blocker ∉ rhoTyped.takenClasses rhoComm h := by
  intro hit
  change blocker ∈ (↑[rhoTyped.classOf (instantiate h commInput),
    rhoTyped.classOf (instantiate h commOutput)] : Multiset rhoTyped.MemberClass) at hit
  rcases List.mem_cons.mp (Multiset.mem_coe.mp hit) with input | rest
  · have eq := rhoTyped_similar_iff.mp (rhoTyped.classOf_eq_iff.mp input.symm)
    erw [instantiate_commInput h] at eq
    cases eq
  · have eq := rhoTyped_similar_iff.mp
      (rhoTyped.classOf_eq_iff.mp (List.mem_singleton.mp rest).symm)
    erw [instantiate_commOutput h] at eq
    cases eq

/-- Every unrelated frame passes through. One or more occurrences of the
blocker suppress this reaction, regardless of where they were stored. -/
theorem release_iff (h : Grounding sig rhoComm.frame) (rest : Multiset rhoTyped.MemberClass) :
    Reacts rhoTyped rhoComm [stop] (rhoTyped.takenClasses rhoComm h + rest)
      (rhoTyped.madeSoup rhoComm h + rest) ↔ blocker ∉ rest := by
  rw [fixed_iff rhoTyped rhoComm stop blocker fixed, Multiset.mem_add]
  exact ⟨fun ok hit => ok.1 (.inr hit), fun miss =>
    ⟨fun hit => hit.elim (clear_takes h) miss, h, rest, rfl, rfl, fun _ _ _ mem => nomatch mem⟩⟩

def pair (h : Grounding sig rhoComm.frame) : G [] .pr :=
  rhoFormer.bagOf [instantiate h commInput, instantiate h commOutput]

theorem pair_soup (h : Grounding sig rhoComm.frame) :
    rhoTyped.soup (pair h) = rhoTyped.takenClasses rhoComm h :=
  (rhoTyped.soup_bagOf _).trans (rhoTyped_admissible.taken_soup List.mem_cons_self h)

/-- One source step can require opening a bag before communication. -/
theorem communication (h : Grounding sig rhoComm.frame) :
    AfterHeating (P := rhoTyped) (x := rhoComm) [stop] (initialState rhoTyped.former (pair h))
      (rhoTyped.madeSoup rhoComm h) := by
  rw [afterHeating_iff (x := rhoComm) [stop] rhoTyped_admissible List.mem_cons_self
    (rhoTyped.initial_holds (pair h)), pair_soup]
  simpa only [add_zero] using (release_iff h 0).mpr (Multiset.notMem_zero _)

/-- Local closure adds a spurious step. The surrounding blocker defeats the
actual compiled rule, even when the communicating pair is in a nested bag. -/
theorem spurious_step (h : Grounding sig rhoComm.frame) :
    Beside (Reacts rhoTyped rhoComm [stop])
        (rhoTyped.takenClasses rhoComm h + {blocker}) (rhoTyped.madeSoup rhoComm h + {blocker}) ∧
      ¬ AfterHeating (P := rhoTyped) (x := rhoComm) [stop]
        (initialState rhoTyped.former (rhoFormer.bagOf [pair h, dropqT zeroT]))
        (rhoTyped.madeSoup rhoComm h + {blocker}) := by
  have localStep : Reacts rhoTyped rhoComm [stop] (rhoTyped.takenClasses rhoComm h)
      (rhoTyped.madeSoup rhoComm h) := by
    simpa only [add_zero] using (release_iff h 0).mpr (Multiset.notMem_zero _)
  refine ⟨⟨_, _, {blocker}, localStep, rfl, rfl⟩, ?_⟩
  have member : rhoFormer.IsMember (dropqT zeroT) := rhoFormer_isMember_iff.mpr rfl
  rw [afterHeating_iff (x := rhoComm) [stop] rhoTyped_admissible List.mem_cons_self
    (rhoTyped.initial_holds (rhoFormer.bagOf [pair h, dropqT zeroT]))]
  have first : rhoTyped.soup (rhoFormer.bagOf [pair h, dropqT zeroT]) =
      rhoTyped.takenClasses rhoComm h + {blocker} := by
    have last : rhoTyped.soup (dropqT zeroT) = {blocker} := rhoTyped.soup_of_isMember member
    refine (rhoTyped.soup_bagOf [pair h, dropqT zeroT]).trans ?_
    change [rhoTyped.soup (pair h), rhoTyped.soup (dropqT zeroT)].sum = _
    rw [List.sum_cons, List.sum_singleton, pair_soup, last]
  rw [first, release_iff]
  exact fun miss => miss (Multiset.mem_singleton_self _)

/-- A guard on the binding input itself passes on the empty remainder.
On the actual input the taken occurrence refutes it. -/
theorem rest_only_wrong (h : Grounding sig rhoComm.frame) :
    Clear rhoTyped rhoComm [commInput] h 0 ∧
      ¬ Reacts rhoTyped rhoComm [commInput] (rhoTyped.takenClasses rhoComm h)
        (rhoTyped.madeSoup rhoComm h) :=
  ⟨fun _ _ _ _ => Multiset.notMem_zero _,
    take_blocks rhoTyped rhoComm [commInput] List.mem_cons_self List.mem_cons_self _ _⟩

/-- A guard on a packed row sees a bag. On its exposed contents it sees the
blocker. This separates the readiness condition from an ordinary row check. -/
theorem hidden_blocker (h : Grounding sig rhoComm.frame) :
    let packed := rhoFormer.bagOf [dropqT zeroT]
    Clear rhoTyped rhoComm [stop] h {rhoTyped.classOf packed} ∧
      ¬ Clear rhoTyped rhoComm [stop] h (rhoTyped.soup packed) := by
  intro packed
  have member : rhoFormer.IsMember (dropqT zeroT) := rhoFormer_isMember_iff.mpr rfl
  constructor
  · intro g _ q inside hit
    rw [List.mem_singleton.mp inside, fixed] at hit
    have same := rhoTyped.classOf_eq_iff.mp (Multiset.mem_singleton.mp hit)
    have weight := rhoTyped_admissible.weight_alike same
    have zero : rhoFormer.weight packed = 0 := weight.symm.trans member.weight_eq
    exact ((rhoFormer.weight_eq_zero_iff packed).mp zero).2.2 (dropqT zeroT) rhoFormer.nilT rfl
  · intro clear
    apply clear h (fun _ _ => rhoTyped.similar_refl _) stop List.mem_cons_self
    have eq : rhoTyped.soup packed = {blocker} := by
      refine (rhoTyped.soup_bagOf [dropqT zeroT]).trans ?_
      change [rhoTyped.soup (dropqT zeroT)].sum = _
      rw [List.sum_singleton]
      exact rhoTyped.soup_of_isMember member
    rw [fixed, eq]
    exact Multiset.mem_singleton_self _

end Controls

#print axioms clear_of_rigid
#print axioms beside_iff
#print axioms fixed_iff
#print axioms fires_iff_reacts
#print axioms fires_at_iff
#print axioms afterHeating_iff
#print axioms Controls.communication
#print axioms Controls.spurious_step
#print axioms Controls.rest_only_wrong
#print axioms Controls.hidden_blocker

end Mettapedia.GSLT.Compilation.Hosting.Soup.WholeBagAbsence
