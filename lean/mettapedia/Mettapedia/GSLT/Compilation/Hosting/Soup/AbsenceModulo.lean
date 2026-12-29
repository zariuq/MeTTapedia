module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.WholeBagAbsence
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation.Translation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation.Effects

/-!
# Negative membership modulo the equations of a soup presentation

Singleton bags detect both failure of descent and failure to test actual
membership. A fixed syntactic test works exactly when its class contains
no other allowed representative. A canonical comparison works exactly
when its kernel is similarity.

For the reflective calculus, canonicalize closed names at their actual
binder depth. Process constructors remain visible. In particular a
receiver keeps both variables of its continuation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.WholeBagAbsence

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting

section Descent

variable {S : Signature} (P : Presentation S)

local notation "Row" => ClosedTerm S P.former.proc

/-- Descent allows an arbitrary predicate on classes. It is equivalent to
invariance of the positive test in both the question and the stored row.
The admissible families may, for instance, restrict the rows to exposed
members and the questions to instances of a particular pattern. -/
theorem descends_on_iff (queries members : Row → Prop) (hit : Row → Row → Prop) :
    (∃ test : P.MemberClass → Multiset P.MemberClass → Prop,
      ∀ q, queries q → ∀ rows : Multiset Row, (∀ r ∈ rows, members r) →
        ((∀ r ∈ rows, ¬ hit q r) ↔ test (P.classOf q) (rows.map P.classOf))) ↔
    ∀ q q' r r', queries q → queries q' → members r → members r' →
      P.Similar q q' → P.Similar r r' → (hit q r ↔ hit q' r') := by
  constructor
  · rintro ⟨test, correct⟩ q q' r r' aq aq' ar ar' hq hr
    have single (a b : Row) (qa : queries a) (rb : members b) :
        ¬ hit a b ↔ test (P.classOf a) {P.classOf b} := by
      simpa using correct a qa {b} (fun _ mem => (Multiset.mem_singleton.mp mem).symm ▸ rb)
    have neg : ¬ hit q r ↔ ¬ hit q' r' := by
      rw [single q r aq ar, single q' r' aq' ar', P.classOf_eq_iff.mpr hq, P.classOf_eq_iff.mpr hr]
    exact not_iff_not.mp neg
  · intro respect
    refine ⟨fun question bag => ∀ a b, queries a → members b → P.classOf a = question →
      P.classOf b ∈ bag → ¬ hit a b, ?_⟩
    intro q tested rows allowed
    constructor
    · intro miss a b qa rb eq mem
      obtain ⟨v, inside, same⟩ := Multiset.mem_map.mp mem
      exact fun yes => miss v inside ((respect a q b v qa tested rb (allowed v inside)
        (P.classOf_eq_iff.mp eq) (P.classOf_eq_iff.mp same.symm)).mp yes)
    · intro miss r mem
      exact miss q r tested (allowed r mem) rfl (Multiset.mem_map.mpr ⟨r, mem, rfl⟩)

theorem descends_iff (hit : Row → Row → Prop) :
    (∃ test : P.MemberClass → Multiset P.MemberClass → Prop, ∀ q (rows : Multiset Row),
      (∀ r ∈ rows, ¬ hit q r) ↔ test (P.classOf q) (rows.map P.classOf)) ↔
    ∀ q q' r r', P.Similar q q' → P.Similar r r' → (hit q r ↔ hit q' r') := by
  simpa using descends_on_iff P (· ∈ (Set.univ : Set Row)) (· ∈ (Set.univ : Set Row)) hit

/-- Testing absence of the question's own class is stronger than descent.
The positive relation must agree with similarity on the tested domain. -/
theorem absence_exact_iff (queries members : Row → Prop) (hit : Row → Row → Prop) :
    (∀ q, queries q → ∀ rows : Multiset Row, (∀ r ∈ rows, members r) →
      ((∀ r ∈ rows, ¬ hit q r) ↔ P.classOf q ∉ rows.map P.classOf)) ↔
    ∀ q, queries q → ∀ r, members r → (hit q r ↔ P.Similar q r) := by
  constructor
  · intro all q tested r allowed
    have single := all q tested {r} (by simpa)
    apply not_iff_not.mp
    simpa [P.classOf_eq_iff] using single
  · intro exactAt q tested rows allowed
    constructor
    · intro miss mem
      obtain ⟨r, inside, eq⟩ := Multiset.mem_map.mp mem
      exact miss r inside ((exactAt q tested r (allowed r inside)).mpr
        (P.classOf_eq_iff.mp eq.symm))
    · intro miss r inside yes
      exact miss (Multiset.mem_map.mpr ⟨r, inside, (P.classOf_eq_iff.mpr
        ((exactAt q tested r (allowed r inside)).mp yes)).symm⟩)

/-- A syntactic test may work on a restricted family even if the
presentation has nontrivial equations elsewhere. -/
theorem syntactic_absence_iff (q : Row) :
    (∀ rows : Multiset Row, (∀ r ∈ rows, P.former.IsMember r) →
      (q ∉ rows ↔ P.classOf q ∉ rows.map P.classOf)) ↔
    ∀ r, P.former.IsMember r → P.Similar q r → q = r := by
  constructor
  · intro works r allowed same
    have single := (works {r} (by simpa)).mp
    by_contra ne
    exact single (by simpa using ne) (by simp [P.classOf_eq_iff.mpr same])
  · intro rigid rows allowed
    constructor
    · intro miss hit
      obtain ⟨r, inside, same⟩ := Multiset.mem_map.mp hit
      exact miss ((rigid r (allowed r inside) (P.classOf_eq_iff.mp same.symm)).symm ▸ inside)
    · intro miss hit
      exact miss (Multiset.mem_map.mpr ⟨q, hit, rfl⟩)

/-- Normalize both the queried member and every occurrence in the bag.
Even on singleton inputs this forces soundness and completeness of the key. -/
theorem normalize_absence_iff {K : Type*} (key : Row → K) :
    (∀ q (rows : Multiset Row), key q ∉ rows.map key ↔ P.classOf q ∉ rows.map P.classOf) ↔
    ∀ q r, key q = key r ↔ P.Similar q r := by
  constructor
  · intro correct q r
    apply not_iff_not.mp
    simpa [P.classOf_eq_iff] using correct q {r}
  · intro exactKey q rows
    apply not_congr
    simp only [Multiset.mem_map, exactKey, P.classOf_eq_iff]

/-- Every compatible grounding of a native pattern is tested, even if
the positive part of the rule does not determine a unique grounding. -/
theorem clear_normalized {K : Type*} (key : Row → K)
    (exactKey : ∀ q r, key q = key r ↔ P.Similar q r)
    (x : Reaction S P.former.proc) (tests : Tests P x) (h : Grounding S x.frame)
    (rows : Multiset Row) :
    Clear P x tests h (rows.map P.classOf) ↔
      ∀ g : Grounding S x.frame, (∀ t ∈ x.take, P.Similar (instantiate g t) (instantiate h t)) →
        ∀ q ∈ tests, key (instantiate g q) ∉ rows.map key := by
  unfold Clear
  simp only [(normalize_absence_iff P key).mpr exactKey]

/-- Reading a compiled firing using canonical membership. The residual
bag still records multiplicities, while each negative check ranges over
the whole pre-state, including the selected occurrences. -/
theorem fires_normalized {K : Type*} (key : Row → K)
    (exactKey : ∀ q r, key q = key r ↔ P.Similar q r)
    (ok : P.Admissible) (x : Reaction S P.former.proc) (listed : x ∈ P.reactions)
    (tests : Tests P x) {s : SoupState S} {v : ℕ → Row} (reads : P.Reads s v)
    (exposed : ∀ i ∈ s.present, P.former.IsMember (v i)) (out : Multiset P.MemberClass) :
    Fires tests s out ↔
      ∃ (h : Grounding S x.frame) (rest : Multiset P.MemberClass),
        (s.present.val.map v).map P.classOf = P.takenClasses x h + rest ∧
        out = P.madeSoup x h + rest ∧
        ∀ g : Grounding S x.frame, (∀ t ∈ x.take, P.Similar (instantiate g t) (instantiate h t)) →
          ∀ q ∈ tests, key (instantiate g q) ∉ (s.present.val.map v).map key := by
  have classes : s.present.val.map (fun i => P.classOf (v i)) = (s.present.val.map v).map P.classOf := by
    rw [Multiset.map_map]
    rfl
  rw [fires_iff_reacts tests ok listed reads exposed, classes, Reacts]
  simp only [clear_normalized P key exactKey x tests]

end Descent

namespace TwinNormalization

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Canonical (canonicalize)
open Mettapedia.OSLF.MeTTaIL.ScopedPattern (binderSafeAt)
open Mettapedia.OSLF.MeTTaIL.DerivedPresentationSyntax

variable {Γ : Ctx sig} {s : Srt}

/-- Canonicalizing a name preserves its sort and the number of enclosing
input binders, so the inverse translation always succeeds there. -/
theorem canonical_name_exists (n : G Γ .nm) (m : ℕ) (scope : Γ = pairs m) :
    ∃ c : G (pairs m) .nm,
      toTwin m .nm (canonicalize (read n)) = some c ∧ read c = canonicalize (read n) := by
  have typed := CanonicalTyping.canonicalize_nameWellSorted _ (read_sorted n m scope)
  have shape := represent_name typed (fun x mem => (List.mem_replicate.mp mem).2)
  rw [List.length_replicate] at shape
  obtain ⟨c, eq⟩ := shape
  exact ⟨c, eq ▸ toTwin_read c m rfl, eq⟩

def channel (n : G Γ .nm) (m : ℕ) (scope : Γ = pairs m) : G Γ .nm :=
  scope.symm ▸ (toTwin m .nm (canonicalize (read n))).get (by
    obtain ⟨c, found, _⟩ := canonical_name_exists n m scope
    rw [found]
    rfl)

theorem read_channel (n : G Γ .nm) (m : ℕ) (scope : Γ = pairs m) :
    read (channel n m scope) = canonicalize (read n) := by
  subst Γ
  obtain ⟨c, found, eq⟩ := canonical_name_exists n m rfl
  simp [channel, found, eq]

theorem channel_similar (n : G Γ .nm) (m : ℕ) (scope : Γ = pairs m) (closed : Closed n) :
    Similar n (channel n m scope) := by
  apply Similar.name closed
  · unfold Closed
    rw [read_channel]
    exact CanonicalTyping.canonicalize_binderSafeAt _ 0 closed
  · rw [read_channel]
    exact Canonical.canonicalize_sound _

/-- Rebuild the same native term, including ordered process lists and
the two fresh variables under input. At a sealed name we can normalize
the whole channel. An open quote admits only recursive congruence. -/
def normal : ∀ {Δ : Ctx sig} {t : Srt}, G Δ t → (m : ℕ) → Δ = pairs m → G Δ t
  | _, _, .var v, _, _ => .var v
  | _, _, .op (.inl .zero) .nil, _, _ => zeroT
  | _, _, .op (.inl .pnil) .nil, _, _ => pnilT
  | _, _, .op (.inl .bag) (.cons l .nil), m, h => bagT (normal l m h)
  | _, _, .op (.inl .pcons) (.cons p (.cons l .nil)), m, h =>
      pconsT (normal p m h) (normal l m h)
  | _, _, .op (.inl .input) (.cons c (.cons b .nil)), m, h =>
      inputT (normal c m h) (normal b (m + 1) (by rw [h]; rfl))
  | _, _, .op (.inl .output) (.cons c (.cons p .nil)), m, h =>
      outputT (normal c m h) (normal p m h)
  | _, _, .op (.inl .dropq) (.cons p .nil), m, h => dropqT (normal p m h)
  | _, _, .op (.inl .quote) (.cons p .nil), m, h =>
      if Closed (quoteT p) then channel (quoteT p) m h else quoteT (normal p m h)
  | _, _, .op (.inr o) _, _, _ => o.key.elim

theorem normal_similar : ∀ {Δ : Ctx sig} {t : Srt} (v : G Δ t) (m : ℕ) (h : Δ = pairs m),
    Similar v (normal v m h)
  | _, _, .var v, _, _ => .var v
  | _, _, .op (.inl .zero) .nil, _, _ => .zero
  | _, _, .op (.inl .pnil) .nil, _, _ => .pnil
  | _, _, .op (.inl .bag) (.cons l .nil), m, h => .bag (normal_similar l m h)
  | _, _, .op (.inl .pcons) (.cons p (.cons l .nil)), m, h =>
      .pcons (normal_similar p m h) (normal_similar l m h)
  | _, _, .op (.inl .input) (.cons c (.cons b .nil)), m, h =>
      .input (normal_similar c m h) (normal_similar b (m + 1) (by rw [h]; rfl))
  | _, _, .op (.inl .output) (.cons c (.cons p .nil)), m, h =>
      .output (normal_similar c m h) (normal_similar p m h)
  | _, _, .op (.inl .dropq) (.cons p .nil), m, h => .dropq (normal_similar p m h)
  | _, _, .op (.inl .quote) (.cons p .nil), m, h => by
      rw [normal]
      split
      · exact channel_similar _ m h ‹_›
      · exact .quote (normal_similar p m h)
  | _, _, .op (.inr o) _, _, _ => o.key.elim

theorem normal_closed (n : G Γ .nm) (m : ℕ) (scope : Γ = pairs m) (closed : Closed n) :
    normal n m scope = channel n m scope := by
  match n, closed with
  | .var v, hyp =>
    change decide (half (position v) < 0) = true at hyp
    exact (Nat.not_lt_zero _ (of_decide_eq_true hyp)).elim
  | .op (.inl .quote) (.cons p .nil), hyp => rw [normal, ite_eq_left hyp]
  | .op (.inr o) _, _ => exact o.key.elim

theorem normal_of_similar {a b : G Γ s} (same : Similar a b) :
    ∀ (m : ℕ) (scope : Γ = pairs m), normal a m scope = normal b m scope := by
  induction same with
  | var | zero | pnil => intros; rfl
  | @name Δ a b ha hb eq =>
    intro d scope
    subst Δ
    rw [normal_closed _ d rfl ha, normal_closed _ d rfl hb]
    apply read_injective
    rw [read_channel, read_channel]
    exact similar_canonical (.name ha hb eq)
  | bag _ ih => intro d h; exact congrArg bagT (ih d h)
  | pcons _ _ head tail =>
    intro d h
    exact congrArg₂ pconsT (head d h) (tail d h)
  | input _ _ c b =>
    intro d h
    exact congrArg₂ inputT (c d h) (b (d + 1) (by rw [h]; rfl))
  | output _ _ c p => intro d h; exact congrArg₂ outputT (c d h) (p d h)
  | dropq _ ih => intro d h; exact congrArg dropqT (ih d h)
  | @quote Δ a b inner ih =>
    intro d scope
    have related := Similar.quote inner
    by_cases closed : Closed (quoteT a)
    · have also := similar_safe related 0 closed
      subst Δ
      rw [normal_closed _ d rfl closed, normal_closed _ d rfl also]
      apply read_injective
      rw [read_channel, read_channel]
      exact similar_canonical related
    · have other : ¬ Closed (quoteT b) := fun ok => closed (similar_safe (similar_symm related) 0 ok)
      rw [normal, normal, ite_eq_right closed, ite_eq_right other, ih d scope]

theorem normal_eq_iff (a b : G Γ s) (m : ℕ) (scope : Γ = pairs m) :
    normal a m scope = normal b m scope ↔ Similar a b := by
  refine ⟨fun eq => ?_, fun h => normal_of_similar h m scope⟩
  have left := normal_similar a m scope
  rw [eq] at left
  exact similar_trans left (similar_symm (normal_similar b m scope))

theorem normal_idempotent (a : G Γ s) (m : ℕ) (scope : Γ = pairs m) :
    normal (normal a m scope) m scope = normal a m scope :=
  normal_of_similar (similar_symm (normal_similar a m scope)) m scope

def row (v : G [] .pr) : G [] .pr := normal v 0 rfl

theorem row_eq_iff (u v : G [] .pr) : row u = row v ↔ rhoTyped.Similar u v :=
  (normal_eq_iff u v 0 rfl).trans rhoTyped_similar_iff.symm

theorem row_absent_iff (q : G [] .pr) (rows : Multiset (G [] .pr)) :
    row q ∉ rows.map row ↔ rhoTyped.classOf q ∉ rows.map rhoTyped.classOf :=
  (normalize_absence_iff rhoTyped row).mpr row_eq_iff q rows

/-- Canonical membership in the native grounding condition for every
reaction and every multiset of concrete rows. -/
theorem clear_iff (x : Reaction sig .pr) (tests : Tests rhoTyped x)
    (h : Soup.Grounding sig x.frame) (rows : Multiset (G [] .pr)) :
    Clear rhoTyped x tests h (rows.map rhoTyped.classOf) ↔
      ∀ g : Soup.Grounding sig x.frame,
        (∀ t ∈ x.take, rhoTyped.Similar (instantiate g t) (instantiate h t)) →
        ∀ q ∈ tests, row (instantiate g q) ∉ rows.map row :=
  clear_normalized rhoTyped row row_eq_iff x tests h rows

/-! ## A retraction inside a continuation -/

/-- The name equation holds below any number of binders when its
argument is sealed. The converse cancellation on processes need not hold. -/
theorem retract_name (p : G Γ .pr) (sealedName : Closed (quoteT p)) :
    Similar (quoteT (dropqT p)) (quoteT p) := by
  refine .name ?_ sealedName (StructuralCongruence.quote_drop (read (quoteT p)))
  have ok : binderSafeAt "NQuote" 0 (read p) = true := by
    simpa [Closed, read_quote, binderSafeAt] using sealedName
  simp [Closed, read_quote, read_dropq, binderSafeAt,
    Mettapedia.OSLF.MeTTaIL.ScopedPattern.binderSafeListAt, ok]

/-- The channel in the outer output of the body may change. The inner
output uses the received name and its twin. -/
def receiver {V : Type} {D : V → MetaArity sig}
    (c : Term (signature sig D) [.nm, .pr] .nm) : Term (signature sig D) [] .pr :=
  inputT (quoteT zeroT) (outputT c (outputT nameVar twinVar))

def query : G [] .pr := receiver (quoteT zeroT)

def expanded : G [] .pr := receiver (quoteT (dropqT zeroT))

def probe : Term (signature sig commArity) [] .pr := receiver (quoteT zeroT)

theorem query_ne : query ≠ expanded := by
  intro eq
  cases eq

theorem same_class : rhoTyped.classOf query = rhoTyped.classOf expanded := by
  apply rhoTyped.classOf_eq_iff.mpr
  apply rhoTyped_similar_iff.mpr
  exact .input (similar_refl _) (.output (similar_symm (retract_name _ (by decide))) (similar_refl _))

/-- Both rows really are members. Syntactic absence distinguishes the
singleton bags, whereas canonical absence rejects either representative. -/
theorem retraction_witness :
    rhoFormer.IsMember query ∧ rhoFormer.IsMember expanded ∧
    query ∉ ({expanded} : Multiset (G [] .pr)) ∧ query ∈ ({query} : Multiset (G [] .pr)) ∧
    ({query} : Multiset (G [] .pr)).map rhoTyped.classOf =
      ({expanded} : Multiset (G [] .pr)).map rhoTyped.classOf ∧
    row query ∈ ({expanded} : Multiset (G [] .pr)).map row := by
  refine ⟨rhoFormer_isMember_iff.mpr rfl, rhoFormer_isMember_iff.mpr rfl,
    fun mem => query_ne (Multiset.mem_singleton.mp mem), Multiset.mem_singleton_self _, ?_, ?_⟩
  · erw [Multiset.map_singleton, Multiset.map_singleton, same_class]
  · rw [Multiset.map_singleton, Multiset.mem_singleton, row_eq_iff]
    exact rhoTyped.classOf_eq_iff.mp same_class

/-- No predicate on bag classes can recover even this fixed syntactic
test on all exposed bags. -/
theorem syntactic_not_invariant :
    ¬ ∃ test : Multiset rhoTyped.MemberClass → Prop,
      ∀ rows : Multiset (G [] .pr), (∀ r ∈ rows, rhoFormer.IsMember r) →
        (query ∉ rows ↔ test (rows.map rhoTyped.classOf)) := by
  rintro ⟨test, correct⟩
  obtain ⟨ordinary, other, miss, hit, eq, _⟩ := retraction_witness
  have yes := (correct {expanded}
    (fun r mem => (Multiset.mem_singleton.mp mem).symm ▸ other)).mp miss
  rw [← eq] at yes
  exact (correct {query} (fun r mem => (Multiset.mem_singleton.mp mem).symm ▸ ordinary)).mpr yes hit

theorem probe_ground (h : Soup.Grounding sig rhoComm.frame) :
    instantiate h probe = query := rfl

/-- The same representative change cannot enable a compiled rule, even
if the inputs had to be exposed by structural steps first. -/
theorem veto {s : SoupState sig} {m : Multiset rhoTyped.MemberClass}
    (holds : rhoTyped.Holds s m) (present : rhoTyped.classOf expanded ∈ m)
    (out : Multiset rhoTyped.MemberClass) :
    ¬ AfterHeating (P := rhoTyped) (x := rhoComm) [probe] s out := by
  rw [afterHeating_iff (x := rhoComm) [probe] rhoTyped_admissible List.mem_cons_self holds,
    fixed_iff rhoTyped rhoComm probe (rhoTyped.classOf expanded)
      (fun h => (congrArg rhoTyped.classOf (probe_ground h)).trans same_class)]
  exact fun step => step.1 present

/-- The process structure below an input remains observable. Canonicalizing
the entire source read-back would collapse the empty bag with the unit there. -/
theorem whole_process_too_coarse :
    let a : G [] .pr := inputT (quoteT zeroT) (bagT pnilT)
    let b : G [] .pr := inputT (quoteT zeroT) zeroT
    canonicalize (read a) = canonicalize (read b) ∧ row a ≠ row b := by
  intro a b
  constructor
  · unfold a b
    rw [canonical_inputT, canonical_inputT, read_bag, read_pnil, Canonical.canonicalize_parallel_empty]
    rfl
  · intro equal
    have same := rhoTyped_similar_iff.mp ((row_eq_iff a b).mp equal)
    unfold a b at same
    cases same with
    | input _ body => cases body

theorem drop_quote_is_visible : row (dropqT zeroT) ≠ row zeroT := by
  intro equal
  have same := rhoTyped_similar_iff.mp ((row_eq_iff _ _).mp equal)
  cases same

/-- This fixed process contains no name position. In the very presentation
that invalidates a syntactic receiver test, its own literal test is exact. -/
theorem stop_absence (rows : Multiset (G [] .pr))
    (exposed : ∀ r ∈ rows, rhoFormer.IsMember r) :
    dropqT zeroT ∉ rows ↔ Controls.blocker ∉ rows.map rhoTyped.classOf := by
  refine (syntactic_absence_iff rhoTyped (dropqT zeroT)).mpr ?_ rows exposed
  intro r _ same
  have pair : Similar (dropqT zeroT) r := rhoTyped_similar_iff.mp same
  cases pair with
  | dropq inner => exact congrArg (fun p : G [] .pr => dropqT p) (similar_zero_inv inner).symm

end TwinNormalization

#print axioms descends_on_iff
#print axioms descends_iff
#print axioms absence_exact_iff
#print axioms syntactic_absence_iff
#print axioms normalize_absence_iff
#print axioms clear_normalized
#print axioms fires_normalized
#print axioms TwinNormalization.canonical_name_exists
#print axioms TwinNormalization.read_channel
#print axioms TwinNormalization.channel_similar
#print axioms TwinNormalization.normal_similar
#print axioms TwinNormalization.normal_closed
#print axioms TwinNormalization.normal_of_similar
#print axioms TwinNormalization.normal_eq_iff
#print axioms TwinNormalization.normal_idempotent
#print axioms TwinNormalization.row_eq_iff
#print axioms TwinNormalization.row_absent_iff
#print axioms TwinNormalization.clear_iff
#print axioms TwinNormalization.retract_name
#print axioms TwinNormalization.query_ne
#print axioms TwinNormalization.same_class
#print axioms TwinNormalization.retraction_witness
#print axioms TwinNormalization.syntactic_not_invariant
#print axioms TwinNormalization.probe_ground
#print axioms TwinNormalization.veto
#print axioms TwinNormalization.whole_process_too_coarse
#print axioms TwinNormalization.drop_quote_is_visible
#print axioms TwinNormalization.stop_absence

end Mettapedia.GSLT.Compilation.Hosting.Soup.WholeBagAbsence
