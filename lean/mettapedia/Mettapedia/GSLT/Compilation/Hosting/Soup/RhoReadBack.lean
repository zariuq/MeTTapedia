module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoInstance
public import Mettapedia.GSLT.Compilation.Hosting.Soup.SourceBisimulation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation.ReactComparison

/-!
# The reflective calculus is the read-back of the soup semantics of its presentation

The compiler's hosting theorem at the reflective presentation (`rhoSoupHosting`) has the soup semantics of
`rhoTyped` as its source. That source is not the reflective calculus modulo its equations (`rhoSource`).

* **It is finer.** The similarity of the presentation compares a continuation and a payload as written, so the bag
  laws do not apply under a prefix. Two sealed terms in one class of the calculus are two states of the soup
  semantics (`swap_same_class`, `swap_distinct_states`).
* **It is larger.** A closed term is sealed when no quote in it contains a bound name (`Closed`). A closed term that
  is not sealed is a state of the soup semantics and is no process of the calculus (`unsealed_not_closed`,
  `unsealed_not_read_back`); there, instantiation is not the substitution of the calculus.

The true statement: the calculus is the soup semantics **read back**.

* **Read-back** (`ReadsBack`) relates a class of the calculus to a state of the soup semantics when the state has
  a sealed term whose reading is in the class.
* It is a functional bisimulation (`readBack`): a state is read back to at most one class
  (`readsBack_functional`), a reaction of soups from a sealed term is a step of the calculus between the classes
  (`readsBack_forth`), and a step of the calculus is a reaction of soups from every sealed term of the class
  (`readsBack_back`). Every class is read back (`readsBack_surjective`).
* **The corollary** (`rhoHostingOfCompiler`): the compiler's theorem carried along read-back is a weak
  correspondence from the reflective calculus modulo its equations to the compiled program. A state is related to
  a class exactly when it represents a process of the class (`rhoHostingOfCompiler_related`): the relation of
  `rhoHosting`, obtained from the theorem for every admissible presentation and from facts about the calculus
  alone.

What is specific to binders and to the reflective reading of substitution, each used at one place:

* instantiation at a similar received process preserves similarity (`similar_made`): the class condition
  `rhoComm_determined`;
* a sealed continuation instantiated at a quoted sealed process is sealed, and its canonical reading is the
  substitution of the calculus (`instantiation_sealed`, `contractum_by_instantiation_canonical`): `primes_made`,
  the made side of `rho_step_iff`;
* similar terms have the same canonical reading, and names with the same canonical reading are similar
  (`similar_canonical`, `Similar.name`): the two directions between matching up to similarity and the
  channel condition of the calculus.

The members of a sealed term are sealed, and their canonical readings are the canonical primes of its reading
(`heats_sealed`); a reaction of soups and a step of the calculus are the same condition on members
(`rhoTyped_reacts_iff`, `rho_step_iff`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ScopedPattern
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Canonical (canonicalize)
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefGSLT
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalBag
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalReaction (GroundComm input output publicStep_iff)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence SilentStep)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus
  (primes primes_zero primes_canonicalize primes_process redex_append consBag bagElements)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation

/-! ## Members up to a function that respects similarity -/

/-- **The members of the values of a held soup**, up to a function that respects similarity: when the soups of a
family of terms add up to the soup of a term, so do the images of their members. -/
theorem Presentation.sum_map_members_of_sum_soup {S : Signature} (P : Presentation S) {β ι : Type*}
    (f : ClosedTerm S P.former.proc → β)
    (respects : ∀ u v : ClosedTerm S P.former.proc, P.Similar u v → f u = f v) (present : Finset ι)
    (value : ι → ClosedTerm S P.former.proc) {u : ClosedTerm S P.former.proc}
    (held : ∑ o ∈ present, P.soup (value o) = P.soup u) :
    ∑ o ∈ present, (P.former.members (value o)).map f = (P.former.members u).map f := by
  have distributes : Multiset.map (P.onClasses f respects) (∑ o ∈ present, P.soup (value o)) =
      ∑ o ∈ present, Multiset.map (P.onClasses f respects) (P.soup (value o)) :=
    map_sum (Multiset.mapAddMonoidHom (P.onClasses f respects)) _ _
  rw [← P.map_onClasses_soup f respects u, ← held, distributes]
  exact Finset.sum_congr rfl fun o _ => (P.map_onClasses_soup f respects (value o)).symm

/-! ## Sealed terms -/

/-- The canonical form of the reading of a closed process term. -/
def canonicalRead (v : G [] .pr) : Pattern := canonicalize (read v)

/-- Similar terms have the same canonical reading. -/
theorem canonicalRead_respects (u v : G [] .pr) (similar : rhoTyped.Similar u v) :
    canonicalRead u = canonicalRead v :=
  similar_canonical (rhoTyped_similar_iff.mp similar)

/-- **The members of a sealed term are sealed, and their canonical readings are the canonical primes of its
reading.** -/
theorem heats_sealed {u : ClosedTerm sig rhoFormer.proc} {m : Multiset (ClosedTerm sig rhoFormer.proc)} {n : ℕ}
    (heats : rhoFormer.Heats u m n) :
    Closed u → (∀ x ∈ m, Closed x) ∧ primes (read u) = m.map canonicalRead := by
  induction heats with
  | unit =>
      intro _
      exact ⟨fun x inside => absurd inside (Multiset.notMem_zero x),
        primes_zero.trans (Multiset.map_zero canonicalRead).symm⟩
  | empty =>
      intro _
      exact ⟨fun x inside => absurd inside (Multiset.notMem_zero x),
        primes_empty_bag.trans (Multiset.map_zero canonicalRead).symm⟩
  | @cons p l m n a b _ _ ihFirst ihRest =>
      intro closed
      obtain ⟨closedFirst, closedRest⟩ := closed_parts (a := p) (r := l) closed
      obtain ⟨sealedFirst, primesFirst⟩ := ihFirst closedFirst
      obtain ⟨sealedRest, primesRest⟩ := ihRest closedRest
      refine ⟨fun x inside => (Multiset.mem_add.mp inside).elim (sealedFirst x) (sealedRest x), ?_⟩
      exact (primes_bag_parts p l).trans
        ((congrArg₂ (fun first second : Multiset Pattern => first + second) primesFirst primesRest).trans
          (Multiset.map_add _ _ _).symm)
  | @member v isMember =>
      intro closed
      refine ⟨fun x inside => ?_, ?_⟩
      · rw [Multiset.mem_singleton.mp inside]
        exact closed
      · exact (primes_of_canonical_prime rfl (prime_value closed (rhoFormer_isMember_iff.mp isMember))).trans
          (Multiset.map_singleton canonicalRead v).symm

theorem closed_of_mem_members {u x : G [] .pr} (closed : Closed u) (inside : x ∈ rhoFormer.members u) :
    Closed x :=
  (heats_sealed (rhoFormer.heats_members u) closed).1 x inside

/-- **The canonical primes of the reading of a sealed term** are the canonical readings of its members. -/
theorem primes_eq_inventory {u : G [] .pr} (closed : Closed u) :
    primes (read u) = (rhoFormer.members u).map canonicalRead :=
  (heats_sealed (rhoFormer.heats_members u) closed).2

/-- A sealed term before a sealed bag is a sealed bag. -/
theorem closed_cons {a : G [] .pr} {r : G [] .ps} (first : Closed a) (rest : Closed (bagT r)) :
    Closed (bagT (pconsT a r)) := by
  obtain ⟨elements, same⟩ := read_ps_ground r
  have restRead : binderSafeAt "NQuote" 0 (read r) = true := rest
  rw [same] at restRead
  have restList : binderSafeListAt "NQuote" 0 elements = true := by
    simpa [binderSafeAt] using restRead
  have both : binderSafeAt "NQuote" 0 (read a) = true ∧ binderSafeListAt "NQuote" 0 elements = true :=
    ⟨first, restList⟩
  show binderSafeAt "NQuote" 0 (consBag (read a) (read r)) = true
  rw [same]
  simpa [consBag, bagElements, binderSafeAt, binderSafeListAt] using both

/-- A term whose members are sealed is sealed. -/
theorem heats_closed {u : ClosedTerm sig rhoFormer.proc} {m : Multiset (ClosedTerm sig rhoFormer.proc)} {n : ℕ}
    (heats : rhoFormer.Heats u m n) : (∀ x ∈ m, Closed x) → Closed u := by
  induction heats with
  | unit => exact fun _ => (by decide : Closed (zeroT : G [] .pr))
  | empty => exact fun _ => (by decide : Closed (bagT (pnilT : G [] .ps)))
  | @cons p l m n a b _ _ ihFirst ihRest =>
      intro areSealed
      exact closed_cons (a := p) (r := l)
        (ihFirst fun x inside => areSealed x (Multiset.mem_add.mpr (.inl inside)))
        (ihRest fun x inside => areSealed x (Multiset.mem_add.mpr (.inr inside)))
  | @member v _ => exact fun areSealed => areSealed v (Multiset.mem_singleton_self v)

/-- **A term is sealed exactly when its members are.** -/
theorem closed_iff_members {u : G [] .pr} : Closed u ↔ ∀ x ∈ rhoFormer.members u, Closed x :=
  ⟨fun closed _ inside => closed_of_mem_members closed inside, heats_closed (rhoFormer.heats_members u)⟩

/-- The bag of a list of sealed terms is sealed. -/
theorem closed_bagOf {vs : List (G [] .pr)} (closed : ∀ v ∈ vs, Closed v) : Closed (rhoFormer.bagOf vs) := by
  induction vs with
  | nil => exact (by decide : Closed (bagT (pnilT : G [] .ps)))
  | cons v vs ih =>
      exact closed_cons (a := v) (r := rhoFormer.listOf vs) (closed v List.mem_cons_self)
        (ih fun w inside => closed w (List.mem_cons_of_mem _ inside))

/-- The canonical primes of the reading of a bag of terms are those of the readings of the terms. -/
theorem primes_bagOf (vs : List (G [] .pr)) :
    primes (read (rhoFormer.bagOf vs)) = (vs.map fun v => primes (read v)).sum := by
  induction vs with
  | nil =>
      rw [List.map_nil, List.sum_nil]
      exact primes_empty_bag
  | cons v vs ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      exact primes_bag_parts v (rhoFormer.listOf vs)

/-- **A sealed term with given members**: a sealed term beside sealed members. -/
theorem exists_sealed_with_members {v : G [] .pr} (closedV : Closed v)
    {R : Multiset (ClosedTerm sig rhoFormer.proc)} (sealedR : ∀ x ∈ R, Closed x)
    (membersR : ∀ x ∈ R, rhoFormer.IsMember x) :
    ∃ w : G [] .pr, Closed w ∧ rhoFormer.members w = rhoFormer.members v + R := by
  refine ⟨rhoFormer.bagOf (v :: R.toList), closed_bagOf fun x inside => ?_, ?_⟩
  · rcases List.mem_cons.mp inside with same | inside
    · rw [same]
      exact closedV
    · exact sealedR x (Multiset.mem_toList.mp inside)
  · have first := rhoFormer.members_bagOf_cons v R.toList
    have second := rhoFormer.members_bagOf_of_members (vs := R.toList)
      fun x inside => membersR x (Multiset.mem_toList.mp inside)
    rw [Multiset.coe_toList] at second
    exact first.trans (congrArg (fun rest => rhoFormer.members v + rest) second)

/-- **A sealed term beside sealed members**, with its soup and the canonical primes of its reading. -/
theorem exists_sealed_beside {v : G [] .pr} (closedV : Closed v) {R : Multiset (ClosedTerm sig rhoFormer.proc)}
    (sealedR : ∀ x ∈ R, Closed x) (membersR : ∀ x ∈ R, rhoFormer.IsMember x) :
    ∃ w : G [] .pr, Closed w ∧ rhoTyped.soup w = rhoTyped.soup v + R.map rhoTyped.classOf ∧
      primes (read w) = primes (read v) + R.map canonicalRead := by
  obtain ⟨w, closedW, membersW⟩ := exists_sealed_with_members closedV sealedR membersR
  refine ⟨w, closedW, ?_, ?_⟩
  · exact (congrArg (Multiset.map rhoTyped.classOf) membersW).trans (Multiset.map_add _ _ _)
  · exact ((primes_eq_inventory closedW).trans (congrArg (Multiset.map canonicalRead) membersW)).trans
      ((Multiset.map_add _ _ _).trans
        (congrArg (fun first : Multiset Pattern => first + R.map canonicalRead)
          (primes_eq_inventory closedV).symm))

/-- The channel and the continuation of a sealed input are sealed, the continuation under its binders. -/
theorem closed_input_parts {c : G [] .nm} {b : G [.nm, .pr] .pr} (closed : Closed (inputT c b)) :
    binderSafeAt "NQuote" 0 (read c) = true ∧ binderSafeAt "NQuote" 1 (read b) = true := by
  have unfolded : binderSafeAt "NQuote" 0 (.apply "PInput" [read c, .lambda none (read b)]) = true := closed
  simpa [binderSafeAt, binderSafeListAt] using unfolded

/-- The channel and the payload of a sealed output are sealed. -/
theorem closed_output_parts {c : G [] .nm} {q : G [] .pr} (closed : Closed (outputT c q)) :
    binderSafeAt "NQuote" 0 (read c) = true ∧ binderSafeAt "NQuote" 0 (read q) = true := by
  have unfolded : binderSafeAt "NQuote" 0 (.apply "POutput" [read c, read q]) = true := closed
  simpa [binderSafeAt, binderSafeListAt] using unfolded

/-- **The made member is the contractum of the calculus**: the canonical primes of a sealed continuation
instantiated at a quoted sealed process are the canonical primes of the substitution of the calculus. -/
theorem primes_made (rule : GroundComm) {b : G [.nm, .pr] .pr} {q : G [] .pr}
    (safeB : binderSafeAt "NQuote" 1 (read b) = true) (safeQ : binderSafeAt "NQuote" 0 (read q) = true)
    (body : rule.body = canonicalize (read b)) (payload : rule.payload = canonicalize (read q)) :
    primes (read (bind (received q) b)) = rule.reactum.1 := by
  rw [← primes_canonicalize, contractum_by_instantiation_canonical b q safeB safeQ, ← body, ← payload,
    primes_canonicalize]
  exact primes_process rule.result

/-! ## Reactions on members -/

/-- The grounding of the unknowns of communication at a channel, a continuation and a payload. -/
def commGrounding (c : G [] .nm) (b : G [.nm, .pr] .pr) (q : G [] .pr) : Assignment commArity (noUnknowns sig)
  | .channel => c
  | .body => b
  | .payload => q

/-- The classes communication takes at a grounding: an input and an output on its channel. -/
theorem takenClasses_rhoComm (h : Grounding sig rhoComm.frame) :
    rhoTyped.takenClasses rhoComm h =
      rhoTyped.classOf (inputT (h CommUnknown.channel) (h CommUnknown.body)) ::ₘ
        {rhoTyped.classOf (outputT (h CommUnknown.channel) (h CommUnknown.payload))} := by
  have unfolded : rhoTyped.takenClasses rhoComm h =
      rhoTyped.classOf (instantiate h commInput) ::ₘ {rhoTyped.classOf (instantiate h commOutput)} := rfl
  exact unfolded.trans (congrArg₂ (fun first second : G [] .pr => rhoTyped.classOf first ::ₘ {rhoTyped.classOf second})
    (instantiate_commInput h) (instantiate_commOutput h))

/-- The soup communication makes at a grounding: the continuation instantiated at the quoted payload and the
payload. -/
theorem madeSoup_rhoComm (h : Grounding sig rhoComm.frame) :
    rhoTyped.madeSoup rhoComm h =
      rhoTyped.soup (bind (received (h CommUnknown.payload)) (h CommUnknown.body)) := by
  have unfolded : rhoTyped.madeSoup rhoComm h = rhoTyped.soup (instantiate h commMade) := by
    show ([rhoTyped.soup (instantiate h commMade)] : List (Multiset rhoTyped.MemberClass)).sum = _
    exact List.sum_singleton
  exact unfolded.trans (congrArg rhoTyped.soup (made_instantiation_ground h))

/-- **A reaction of soups of the reflective presentation, on members**: the members of the first term are an input
and an output on similar channels beside a rest, and the second term has the soup of the continuation
instantiated at the quoted payload and the payload, beside the rest. -/
theorem rhoTyped_reacts_iff {u w : G [] .pr} :
    rhoTyped.Reacts (rhoTyped.soup u) (rhoTyped.soup w) ↔
      ∃ (c₁ c₂ : G [] .nm) (b : G [.nm, .pr] .pr) (q : G [] .pr) (R : Multiset (G [] .pr)),
        rhoFormer.members u = inputT c₁ b ::ₘ outputT c₂ q ::ₘ R ∧ Similar c₁ c₂ ∧
          rhoTyped.soup w = rhoTyped.soup (bind (received q) b) + R.map rhoTyped.classOf := by
  constructor
  · intro reacts
    obtain ⟨r, member, h, rest, taken, made⟩ := reacts.exists_eq
    obtain rfl : r = rhoComm := List.mem_singleton.mp member
    rw [takenClasses_rhoComm h, Multiset.cons_add, Multiset.singleton_add] at taken
    have asMap : (rhoFormer.members u).map rhoTyped.classOf =
        rhoTyped.classOf (inputT (h CommUnknown.channel) (h CommUnknown.body)) ::ₘ
          rhoTyped.classOf (outputT (h CommUnknown.channel) (h CommUnknown.payload)) ::ₘ rest := taken
    classical
    obtain ⟨x, insideX, classX, erasedX⟩ := (Multiset.map_eq_cons rhoTyped.classOf _ _ _).mpr asMap
    obtain ⟨y, insideY, classY, erasedY⟩ := (Multiset.map_eq_cons rhoTyped.classOf _ _ _).mpr erasedX
    have similarX : Similar (inputT (h CommUnknown.channel) (h CommUnknown.body)) x :=
      rhoTyped_similar_iff.mp (rhoTyped.classOf_eq_iff.mp classX.symm)
    have similarY : Similar (outputT (h CommUnknown.channel) (h CommUnknown.payload)) y :=
      rhoTyped_similar_iff.mp (rhoTyped.classOf_eq_iff.mp classY.symm)
    obtain ⟨c₁, b, rfl, onChannel₁, onBody⟩ := similar_input_inv similarX
    obtain ⟨c₂, q, rfl, onChannel₂, onPayload⟩ := similar_output_inv similarY
    refine ⟨c₁, c₂, b, q, ((rhoFormer.members u).erase (inputT c₁ b)).erase (outputT c₂ q), ?_, ?_, ?_⟩
    · exact (Multiset.cons_erase insideX).symm.trans
        (congrArg (Multiset.cons (inputT c₁ b)) (Multiset.cons_erase insideY).symm)
    · exact similar_trans (similar_symm onChannel₁) onChannel₂
    · have alike : rhoTyped.soup (bind (received (h CommUnknown.payload)) (h CommUnknown.body)) =
          rhoTyped.soup (bind (received q) b) :=
        rhoTyped_admissible.members_alike (rhoTyped_similar_iff.mpr (similar_made onBody onPayload))
      have result : rhoTyped.soup w =
          rhoTyped.soup (bind (received (h CommUnknown.payload)) (h CommUnknown.body)) + rest :=
        made.trans (congrArg (fun m => m + rest) (madeSoup_rhoComm h))
      exact result.trans (congrArg₂ (fun first second : Multiset rhoTyped.MemberClass => first + second) alike
        erasedY.symm)
  · rintro ⟨c₁, c₂, b, q, R, shape, channels, made⟩
    have onOutput : rhoTyped.classOf (outputT c₂ q) = rhoTyped.classOf (outputT c₁ q) :=
      rhoTyped.classOf_eq_iff.mpr (rhoTyped_similar_iff.mpr (Similar.output (similar_symm channels) (similar_refl q)))
    have members : (rhoFormer.members u).map rhoTyped.classOf =
        rhoTyped.classOf (inputT c₁ b) ::ₘ rhoTyped.classOf (outputT c₁ q) ::ₘ R.map rhoTyped.classOf :=
      (congrArg (Multiset.map rhoTyped.classOf) shape).trans
        ((Multiset.map_cons _ _ _).trans
          (congrArg (Multiset.cons (rhoTyped.classOf (inputT c₁ b)))
            ((Multiset.map_cons _ _ _).trans
              (congrArg (fun first => first ::ₘ R.map rhoTyped.classOf) onOutput))))
    have classes : rhoTyped.takenClasses rhoComm (commGrounding c₁ b q) + R.map rhoTyped.classOf =
        rhoTyped.classOf (inputT c₁ b) ::ₘ rhoTyped.classOf (outputT c₁ q) ::ₘ R.map rhoTyped.classOf := by
      have step := congrArg (fun m => m + R.map rhoTyped.classOf) (takenClasses_rhoComm (commGrounding c₁ b q))
      rw [Multiset.cons_add, Multiset.singleton_add] at step
      exact step
    have taken : rhoTyped.soup u =
        rhoTyped.takenClasses rhoComm (commGrounding c₁ b q) + R.map rhoTyped.classOf :=
      members.trans classes.symm
    have result : rhoTyped.soup w =
        rhoTyped.madeSoup rhoComm (commGrounding c₁ b q) + R.map rhoTyped.classOf :=
      made.trans (congrArg (fun m => m + R.map rhoTyped.classOf) (madeSoup_rhoComm (commGrounding c₁ b q)).symm)
    exact (congrArg₂ rhoTyped.Reacts taken result).mpr
      (Presentation.Reacts.mk (P := rhoTyped) rhoComm (List.mem_singleton.mpr rfl) (commGrounding c₁ b q)
        (R.map rhoTyped.classOf))

/-- **A step of the reflective calculus from the reading of a sealed term, on members**: the members of the term
are an input and an output whose channels have the same canonical reading beside a rest, and the canonical primes
of the target are those of the continuation instantiated at the quoted payload and the payload, beside the
canonical readings of the rest. -/
theorem rho_step_iff {u : G [] .pr} (closed : Closed u) {P' : RhoProcess} :
    rhoLanguageDefGSLT.Step (rowProcess u closed) P' ↔
      ∃ (c₁ c₂ : G [] .nm) (b : G [.nm, .pr] .pr) (q : G [] .pr) (R : Multiset (G [] .pr)),
        rhoFormer.members u = inputT c₁ b ::ₘ outputT c₂ q ::ₘ R ∧
          canonicalize (read c₁) = canonicalize (read c₂) ∧
          primes P'.1 = primes (read (bind (received q) b)) + R.map canonicalRead := by
  refine (publicStep_iff _ _).trans ⟨?_, ?_⟩
  · rintro ⟨rule, residue, source, target⟩
    have inventory : (rhoFormer.members u).map canonicalRead =
        input rule.inputChannel rule.body ::ₘ output rule.outputChannel rule.payload ::ₘ residue.1 := by
      have first : primes (read u) = (append rule.redex residue).1 := congrArg Subtype.val source
      rw [← primes_eq_inventory closed, first, redex_append]
    classical
    obtain ⟨x, insideX, readX, erasedX⟩ := (Multiset.map_eq_cons canonicalRead _ _ _).mpr inventory
    obtain ⟨y, insideY, readY, erasedY⟩ := (Multiset.map_eq_cons canonicalRead _ _ _).mpr erasedX
    have flatX : spine x = 0 := rhoFormer_isMember_iff.mp (rhoFormer.isMember_of_mem_members insideX)
    have flatY : spine y = 0 :=
      rhoFormer_isMember_iff.mp (rhoFormer.isMember_of_mem_members (Multiset.mem_of_mem_erase insideY))
    obtain ⟨c₁, b, rfl, channel₁, body⟩ := input_value flatX readX
    obtain ⟨c₂, q, rfl, channel₂, payload⟩ := output_value flatY readY
    have closedX : Closed (inputT c₁ b) := closed_of_mem_members closed insideX
    have closedY : Closed (outputT c₂ q) := closed_of_mem_members closed (Multiset.mem_of_mem_erase insideY)
    refine ⟨c₁, c₂, b, q, ((rhoFormer.members u).erase (inputT c₁ b)).erase (outputT c₂ q), ?_, ?_, ?_⟩
    · exact (Multiset.cons_erase insideX).symm.trans
        (congrArg (Multiset.cons (inputT c₁ b)) (Multiset.cons_erase insideY).symm)
    · have channels : canonicalize (canonicalize (read c₁)) = canonicalize (canonicalize (read c₂)) := by
        rw [channel₁, channel₂]
        exact rule.channels
      rwa [Canonical.canonicalize_idempotent, Canonical.canonicalize_idempotent] at channels
    · have made : primes (read (bind (received q) b)) = rule.reactum.1 :=
        primes_made rule (closed_input_parts closedX).2 (closed_output_parts closedY).2 body.symm payload.symm
      have result : primes P'.1 = rule.reactum.1 + residue.1 := congrArg Subtype.val target
      exact result.trans (congrArg₂ (fun first second : Multiset Pattern => first + second) made.symm
        erasedY.symm)
  · rintro ⟨c₁, c₂, b, q, R, shape, channels, made⟩
    have insideX : inputT c₁ b ∈ rhoFormer.members u := by
      rw [shape]
      exact Multiset.mem_cons_self _ _
    have insideY : outputT c₂ q ∈ rhoFormer.members u := by
      rw [shape]
      exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    have insideR : ∀ x ∈ R, x ∈ rhoFormer.members u := by
      intro x inside
      rw [shape]
      exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem inside)
    have closedX : Closed (inputT c₁ b) := closed_of_mem_members closed insideX
    have closedY : Closed (outputT c₂ q) := closed_of_mem_members closed insideY
    have primeR : ∀ pattern ∈ R.map canonicalRead, IsPrime pattern := by
      intro pattern inside
      obtain ⟨x, insideX', rfl⟩ := Multiset.mem_map.mp inside
      exact prime_value (closed_of_mem_members closed (insideR x insideX'))
        (rhoFormer_isMember_iff.mp (rhoFormer.isMember_of_mem_members (insideR x insideX')))
    obtain ⟨rule, inputChannel, outputChannel, ruleBody, rulePayload⟩ :
        ∃ rule : GroundComm, rule.inputChannel = canonicalize (read c₁) ∧
          rule.outputChannel = canonicalize (read c₂) ∧ rule.body = canonicalize (read b) ∧
          rule.payload = canonicalize (read q) :=
      ⟨⟨canonicalize (read c₁), canonicalize (read c₂), canonicalize (read b), canonicalize (read q),
        prime_input closedX (canonical_inputT c₁ b), prime_output closedY (canonical_outputT c₂ q),
        congrArg canonicalize channels⟩, rfl, rfl, rfl, rfl⟩
    refine ⟨rule, ⟨R.map canonicalRead, primeR⟩, Subtype.ext ?_, Subtype.ext ?_⟩
    · have redexInventory : (append rule.redex (⟨R.map canonicalRead, primeR⟩ : Bag)).1 =
          input rule.inputChannel rule.body ::ₘ output rule.outputChannel rule.payload ::ₘ R.map canonicalRead :=
        redex_append rule _
      have left : primes (read u) =
          canonicalRead (inputT c₁ b) ::ₘ canonicalRead (outputT c₂ q) ::ₘ R.map canonicalRead := by
        have step := (primes_eq_inventory closed).trans (congrArg (Multiset.map canonicalRead) shape)
        rw [Multiset.map_cons, Multiset.map_cons] at step
        exact step
      have heads : canonicalRead (inputT c₁ b) ::ₘ canonicalRead (outputT c₂ q) ::ₘ R.map canonicalRead =
          input rule.inputChannel rule.body ::ₘ output rule.outputChannel rule.payload ::ₘ
            R.map canonicalRead := by
        rw [inputChannel, outputChannel, ruleBody, rulePayload]
        exact congrArg₂ (fun first second : Pattern => first ::ₘ second ::ₘ R.map canonicalRead)
          (canonical_inputT c₁ b) (canonical_outputT c₂ q)
      exact left.trans (heads.trans redexInventory.symm)
    · have reactum : primes (read (bind (received q) b)) = rule.reactum.1 :=
        primes_made rule (closed_input_parts closedX).2 (closed_output_parts closedY).2 ruleBody rulePayload
      show primes P'.1 = rule.reactum.1 + R.map canonicalRead
      exact made.trans (congrArg (fun m => m + R.map canonicalRead) reactum)

/-! ## Read-back -/

/-- **Read-back**: a class of the reflective calculus is read back from a state of the soup semantics when the
state has a sealed term whose reading is in the class. -/
def ReadsBack (a : rhoSource.Term) (x : (soupSource rhoTyped).Term) : Prop :=
  ∃ (u : G [] .pr) (closed : Closed u), rhoTyped.stateOf u = x ∧ classOf (rowProcess u closed) = a

/-- Processes with the same canonical primes are in the same class. -/
theorem classOf_eq_of_primes {P Q : RhoProcess} (same : primes P.1 = primes Q.1) : classOf P = classOf Q :=
  Quotient.sound ((fromProcess_eq_iff P Q).mp (Subtype.ext same))

/-- **Read-back is functional**: a state of the soup semantics is read back to at most one class. -/
theorem readsBack_functional {a b : rhoSource.Term} {x : (soupSource rhoTyped).Term} (first : ReadsBack a x)
    (second : ReadsBack b x) : a = b := by
  obtain ⟨u, closedU, rfl, rfl⟩ := first
  obtain ⟨v, closedV, same, rfl⟩ := second
  have soups : rhoTyped.soup v = rhoTyped.soup u := rhoTyped.stateOf_eq_iff.mp same
  refine classOf_eq_of_primes ?_
  show primes (read u) = primes (read v)
  rw [primes_eq_inventory closedU, primes_eq_inventory closedV]
  exact (rhoTyped.map_members_eq_of_soup_eq canonicalRead canonicalRead_respects soups).symm

/-- **Every class is read back.** -/
theorem readsBack_surjective (a : rhoSource.Term) : ∃ x, ReadsBack a x := by
  revert a
  refine Quotient.ind fun P => ?_
  obtain ⟨t, same⟩ := represent_closed P
  exact ⟨rhoTyped.stateOf t, t, represent_closed_safe same, rfl, classOf_eq_of_primes (congrArg primes same)⟩

/-- **A reaction of soups from a sealed term is a step of the calculus**, and its target is read back. -/
theorem readsBack_forth {a : rhoSource.Term} {x y : (soupSource rhoTyped).Term} (reads : ReadsBack a x)
    (step : (soupSource rhoTyped).Step x y) : ∃ b, rhoSource.Step a b ∧ ReadsBack b y := by
  obtain ⟨u, closed, rfl, rfl⟩ := reads
  revert step
  refine Quotient.inductionOn y fun w step => ?_
  have reacts : rhoTyped.Reacts (rhoTyped.soup u) (rhoTyped.soup w) := reacts_of_soupSource_step rhoTyped step
  obtain ⟨c₁, c₂, b, q, R, shape, channels, made⟩ := rhoTyped_reacts_iff.mp reacts
  have insideR : ∀ x ∈ R, x ∈ rhoFormer.members u := by
    intro x inside
    rw [shape]
    exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem inside)
  have closedX : Closed (inputT c₁ b) := closed_of_mem_members closed (by
    rw [shape]
    exact Multiset.mem_cons_self _ _)
  have closedY : Closed (outputT c₂ q) := closed_of_mem_members closed (by
    rw [shape]
    exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have closedMade : Closed (bind (received q) b) :=
    (instantiation_sealed b q (closed_input_parts closedX).2 (closed_output_parts closedY).2).2
  obtain ⟨w', closedW', soupW', primesW'⟩ := exists_sealed_beside closedMade (R := R)
    (fun x inside => closed_of_mem_members closed (insideR x inside))
    (fun x inside => rhoFormer.isMember_of_mem_members (insideR x inside))
  exact ⟨classOf (rowProcess w' closedW'),
    rhoSource_step ((rho_step_iff closed (P' := rowProcess w' closedW')).mpr
      ⟨c₁, c₂, b, q, R, shape, similar_canonical channels, primesW'⟩),
    w', closedW', rhoTyped.stateOf_eq_iff.mpr (soupW'.trans made.symm), rfl⟩

/-- **A step of the calculus is a reaction of soups from every sealed term of the class**, and its target is read
back. -/
theorem readsBack_back {a b : rhoSource.Term} {x : (soupSource rhoTyped).Term} (reads : ReadsBack a x)
    (step : rhoSource.Step a b) : ∃ y, (soupSource rhoTyped).Step x y ∧ ReadsBack b y := by
  obtain ⟨u, closed, rfl, rfl⟩ := reads
  obtain ⟨s, t, sameSource, rfl, moved⟩ :
      ∃ s t, Quotient.mk _ s = classOf (rowProcess u closed) ∧ Quotient.mk _ t = b ∧
        rhoLanguageDefGSLT.Step s t := step
  obtain ⟨t', moved', equal⟩ := rhoProcessRewrites_resp_left (Quotient.exact sameSource) moved
  obtain ⟨c₁, c₂, body, q, R, shape, channels, made⟩ := (rho_step_iff closed).mp moved'
  have insideR : ∀ x ∈ R, x ∈ rhoFormer.members u := by
    intro x inside
    rw [shape]
    exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem inside)
  have closedX : Closed (inputT c₁ body) := closed_of_mem_members closed (by
    rw [shape]
    exact Multiset.mem_cons_self _ _)
  have closedY : Closed (outputT c₂ q) := closed_of_mem_members closed (by
    rw [shape]
    exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have similarChannels : Similar c₁ c₂ :=
    Similar.name (closed_input_parts closedX).1 (closed_output_parts closedY).1
      (Canonical.structuralCongruence_of_canonicalize_eq channels)
  have closedMade : Closed (bind (received q) body) :=
    (instantiation_sealed body q (closed_input_parts closedX).2 (closed_output_parts closedY).2).2
  obtain ⟨w, closedW, soupW, primesW⟩ := exists_sealed_beside closedMade (R := R)
    (fun x inside => closed_of_mem_members closed (insideR x inside))
    (fun x inside => rhoFormer.isMember_of_mem_members (insideR x inside))
  have sameClass : classOf (rowProcess w closedW) = classOf t' :=
    classOf_eq_of_primes (primesW.trans made.symm)
  exact ⟨rhoTyped.stateOf w,
    soupSource_step_of_reacts rhoTyped
      (rhoTyped_reacts_iff.mpr ⟨c₁, c₂, body, q, R, shape, similarChannels, soupW⟩),
    w, closedW, rfl, sameClass.trans (Quotient.sound equal).symm⟩

/-- **Read-back is a functional bisimulation** between the reflective calculus modulo its equations and the soup
semantics of the reflective presentation. -/
def readBack : SourceBisimulation rhoSource (soupSource rhoTyped) where
  rel := ReadsBack
  functional := readsBack_functional
  forth := readsBack_forth
  back := readsBack_back

/-! ## The hosting of the reflective calculus, from the compiler's theorem -/

/-- **The compiled reflective calculus hosts the reflective calculus modulo its equations**: the hosting theorem of
the compiler at the reflective presentation, carried along read-back. -/
noncomputable def rhoHostingOfCompiler : WeakCorrespondence rhoSource rhoTarget :=
  alongBisimulation rhoSoupHosting readBack rhoTyped.potential fun _ _ => rfl

/-- **A state holds the soup of a sealed term of a class exactly when it represents a process of the class.** -/
theorem readsBack_hosts_iff {a : rhoSource.Term} {s : State} :
    (∃ x, ReadsBack a x ∧ rhoTyped.Hosts x s) ↔ Hosts a s := by
  constructor
  · rintro ⟨x, ⟨u, closed, rfl, rfl⟩, hosted⟩
    obtain ⟨value, reads, held⟩ := rhoTyped.hosts_stateOf_iff.mp hosted
    have closedValue : ∀ o ∈ s.present, Closed (value o) := by
      intro o present
      refine closed_iff_members.mpr fun x inside => ?_
      have insideOne : rhoTyped.classOf x ∈ rhoTyped.soup (value o) := Multiset.mem_map_of_mem _ inside
      have insideSoup : rhoTyped.classOf x ∈ rhoTyped.soup u := by
        rw [← held]
        exact Multiset.mem_sum.mpr ⟨o, present, insideOne⟩
      have asMap : rhoTyped.classOf x ∈ (rhoFormer.members u).map rhoTyped.classOf := insideSoup
      obtain ⟨y, insideY, classY⟩ := Multiset.mem_map.mp asMap
      have similar : Similar y x := rhoTyped_similar_iff.mp (rhoTyped.classOf_eq_iff.mp classY)
      exact similar_safe similar 0 (closed_of_mem_members closed insideY)
    refine ⟨rowProcess u closed, rfl, value, reads.solvable, fun g solved o present => ?_, closedValue, ?_⟩
    · have similar : ObsSimilar (instantiateObservation g (s.label o)) ⟨[], .pr, value o⟩ :=
        reads.determined g solved o present
      generalize instantiateObservation g (s.label o) = observation at similar ⊢
      cases similar with
      | mk inner => exact ⟨_, rfl, inner⟩
    · have total := rhoTyped.sum_map_members_of_sum_soup canonicalRead canonicalRead_respects s.present value held
      have each : ∑ o ∈ s.present, primes (read (value o)) =
          ∑ o ∈ s.present, (rhoTyped.former.members (value o)).map canonicalRead :=
        Finset.sum_congr rfl fun o present => primes_eq_inventory (closedValue o present)
      exact each.trans (total.trans (primes_eq_inventory closed).symm)
  · rintro ⟨P, rfl, value, represented⟩
    have closedU : Closed (rhoFormer.bagOf (s.present.toList.map value)) := closed_bagOf (by
      intro v inside
      obtain ⟨o, present, rfl⟩ := List.mem_map.mp inside
      exact represented.closed o (Finset.mem_toList.mp present))
    have primesU : primes (read (rhoFormer.bagOf (s.present.toList.map value))) =
        ∑ o ∈ s.present, primes (read (value o)) := by
      have step := primes_bagOf (s.present.toList.map value)
      rw [List.map_map] at step
      exact step.trans (Finset.sum_map_toList s.present _)
    have soupU : ∑ o ∈ s.present, rhoTyped.soup (value o) =
        rhoTyped.soup (rhoFormer.bagOf (s.present.toList.map value)) := by
      have step := rhoTyped.soup_bagOf (s.present.toList.map value)
      exact (step.trans ((congrArg List.sum (List.map_map ..)).trans (Finset.sum_map_toList s.present _))).symm
    refine ⟨rhoTyped.stateOf (rhoFormer.bagOf (s.present.toList.map value)),
      ⟨_, closedU, rfl, classOf_eq_of_primes (primesU.trans represented.inventory_eq)⟩,
      rhoTyped.hosts_stateOf_iff.mpr ⟨value, ⟨represented.solvable, fun g solved o present => ?_⟩, soupU⟩⟩
    obtain ⟨u', at', similar⟩ := represented.determined g solved o present
    exact (congrArg (fun z => ObsSimilar z ⟨[], .pr, value o⟩) at').mpr (ObsSimilar.mk similar)

/-- **The relation of the carried correspondence is the relation of the hosting proved for the calculus alone**: a
state is related to a class exactly when it represents a process of the class. -/
theorem rhoHostingOfCompiler_related {a : rhoSource.Term} {s : State} :
    rhoHostingOfCompiler.related a s ↔ rhoHosting.related a s :=
  readsBack_hosts_iff

/-- What the carried correspondence shows is what the hosting proved for the calculus alone shows. -/
theorem rhoHostingOfCompiler_shows {a : rhoSource.Term} {s : State} :
    rhoHostingOfCompiler.shows a s ↔ rhoHosting.shows a s :=
  readsBack_hosts_iff

/-- **The hosting of the reflective calculus is an instance of the compiler's theorem**: a weak correspondence
from the calculus modulo its equations to the compiled program, with the relation and the observations of
`rhoHosting`, built from the hosting of every admissible presentation and read-back. -/
theorem rhoHosting_of_compiler :
    ∃ C : WeakCorrespondence rhoSource rhoTarget, C.related = rhoHosting.related ∧ C.shows = rhoHosting.shows :=
  ⟨rhoHostingOfCompiler, funext fun _ => funext fun _ => propext rhoHostingOfCompiler_related,
    funext fun _ => funext fun _ => propext rhoHostingOfCompiler_shows⟩

/-- **Every class is hosted.** -/
theorem rhoHostingOfCompiler_hosts_every_class (a : rhoSource.Term) :
    ∃ s, rhoHostingOfCompiler.related a s := by
  obtain ⟨x, reads⟩ := readsBack_surjective a
  obtain ⟨s, hosted⟩ := rhoSoupHosting_hosts_every_state x
  exact ⟨s, x, reads, hosted⟩

/-- **No added divergence**: from a state related to a class of a terminating source state, the compiled program
has no infinite run. -/
theorem rhoHostingOfCompiler_terminates {a : rhoSource.Term} {t : State}
    (hosted : rhoHostingOfCompiler.related a t)
    (accessible : Acc (fun after before => rhoSource.Step before after) a) :
    Acc (fun after before => rhoTarget.Step before after) t :=
  rhoHostingOfCompiler.acc_of_acc accessible hosted

/-! ## The soup semantics is finer and larger than the calculus -/

/-- An output whose payload is the bag of two outputs. -/
def swapLeft : G [] .pr := outputT nameZero (bagT (pconsT outputZero (pconsT outputOutput pnilT)))

/-- The same output with the two components of its payload exchanged. -/
def swapRight : G [] .pr := outputT nameZero (bagT (pconsT outputOutput (pconsT outputZero pnilT)))

theorem swap_closed : Closed swapLeft ∧ Closed swapRight := ⟨by decide, by decide⟩

/-- The two outputs are one class of the calculus: the bag laws apply under the prefix. -/
theorem swap_same_class :
    classOf (rowProcess swapLeft swap_closed.1) = classOf (rowProcess swapRight swap_closed.2) := by
  have congruent : StructuralCongruence (read swapLeft) (read swapRight) :=
    sc_apply_two "POutput" (StructuralCongruence.refl (read nameZero)) bag_laws_not_in_knowledge.1
  exact Quotient.sound (Canonical.canonicalize_eq_of_structuralCongruence congruent (read_hashSetFree _)
    (read_hashSetFree _))

/-- **Finer**: the two outputs are two states of the soup semantics. Read-back is not injective. -/
theorem swap_distinct_states : rhoTyped.stateOf swapLeft ≠ rhoTyped.stateOf swapRight := by
  intro same
  have soups : rhoTyped.soup swapLeft = rhoTyped.soup swapRight := rhoTyped.stateOf_eq_iff.mp same
  have memberLeft : rhoFormer.IsMember swapLeft := rhoFormer_isMember_iff.mpr rfl
  have memberRight : rhoFormer.IsMember swapRight := rhoFormer_isMember_iff.mpr rfl
  rw [rhoTyped.soup_of_isMember memberLeft, rhoTyped.soup_of_isMember memberRight] at soups
  have similar : Similar swapLeft swapRight :=
    rhoTyped_similar_iff.mp (rhoTyped.classOf_eq_iff.mp (Multiset.singleton_inj.mp soups))
  exact bag_laws_not_in_knowledge.2 (similar_output_output similar).2

/-- An input whose continuation holds a quote that contains the bound name. -/
def unsealed : G [] .pr := inputT nameZero quotedTwins

theorem unsealed_not_closed : ¬ Closed unsealed := by decide

/-- **Larger**: a closed term that is not sealed is a state of the soup semantics that is read back to no class
of the calculus. Read-back is not total. -/
theorem unsealed_not_read_back : ¬ ∃ a, ReadsBack a (rhoTyped.stateOf unsealed) := by
  rintro ⟨a, u, closed, same, -⟩
  have soups : rhoTyped.soup u = rhoTyped.soup unsealed := rhoTyped.stateOf_eq_iff.mp same
  have isMember : rhoFormer.IsMember unsealed := rhoFormer_isMember_iff.mpr rfl
  rw [rhoTyped.soup_of_isMember isMember] at soups
  have inside : rhoTyped.classOf unsealed ∈ rhoTyped.soup u := by
    rw [soups]
    exact Multiset.mem_singleton_self _
  have asMap : rhoTyped.classOf unsealed ∈ (rhoFormer.members u).map rhoTyped.classOf := inside
  obtain ⟨y, insideY, classY⟩ := Multiset.mem_map.mp asMap
  have similar : Similar y unsealed := rhoTyped_similar_iff.mp (rhoTyped.classOf_eq_iff.mp classY)
  exact unsealed_not_closed (similar_safe similar 0 (closed_of_mem_members closed insideY))

#print axioms heats_sealed
#print axioms rhoTyped_reacts_iff
#print axioms rho_step_iff
#print axioms readBack
#print axioms readsBack_surjective
#print axioms rhoHostingOfCompiler
#print axioms rhoHostingOfCompiler_related
#print axioms rhoHosting_of_compiler
#print axioms rhoHostingOfCompiler_hosts_every_class
#print axioms swap_same_class
#print axioms swap_distinct_states
#print axioms unsealed_not_read_back

end Mettapedia.GSLT.Compilation.Hosting.Soup
