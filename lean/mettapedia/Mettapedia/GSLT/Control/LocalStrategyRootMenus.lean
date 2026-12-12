module

public import Mettapedia.GSLT.Control.LocalStrategyRuns

/-!
# Local strategies over incomplete root menus

An evaluation can use a witnessed contraction before its root menu is
complete. Passing a root attempt requires a completed empty menu. The
same evaluation, including all its events, is valid when run against
the full menu.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.LocalStrategy

variable {T M F E : Type}

def Language.withRootMenus (language : Language T M F E)
    (roots : T → List (E × T)) (closed : T → Bool) : Language T M F E :=
  { language with roots, closed }

inductive Offer.Refines : Offer T M F E → Offer T M F E → Prop where
  | value : Refines .value .value
  | stuck : Refines .stuck .stuck
  | pending (full : Offer T M F E) : Refines .pending full
  | root {first more fullFirst fullMore}
      (witnessed : first :: more ⊆ fullFirst :: fullMore) :
      Refines (.root first more) (.root fullFirst fullMore)
  | child (mode : M) (place : Place T) (rest : List (Item M F)) :
      Refines (.child mode place rest) (.child mode place rest)

theorem Offer.Refines.refl (offer : Offer T M F E) : offer.Refines offer := by
  cases offer with
  | value => exact .value
  | stuck => exact .stuck
  | pending => exact .pending _
  | root => exact .root fun _ member => member
  | child mode place rest => exact .child mode place rest

variable {language : Language T M F E} {roots : T → List (E × T)} {closed : T → Bool}

theorem inspect_withRootMenus
    (mode : M) (term : T) (word : List (Item M F))
    (sound : roots term ⊆ language.roots term)
    (miss : roots term = [] → closed term = true → language.roots term = [] ∧ language.closed term = true) :
    (inspect (language.withRootMenus roots closed) mode term word).Refines
      (inspect language mode term word) := by
  induction word with
  | nil => exact Offer.Refines.refl _
  | cons instruction rest ih =>
    cases instruction with
    | field field subsidiary =>
      simpa only [inspect, visit, Language.withRootMenus] using
        Offer.Refines.refl (visit language mode term field subsidiary rest)
    | guarded guard field subsidiary =>
      have same : test (language.withRootMenus roots closed) term guard = test language term guard := rfl
      simp only [inspect, same]
      cases test language term guard with
      | none => exact .stuck
      | some holds =>
        cases holds
        · exact ih
        · simpa only [visit, Language.withRootMenus] using
            Offer.Refines.refl (visit language mode term field subsidiary rest)
    | root =>
      cases seen : roots term with
      | nil =>
        by_cases done_ : closed term = true
        · obtain ⟨full, settled⟩ := miss seen done_
          simpa [inspect, Language.withRootMenus, seen, done_, full, settled] using ih
        · simpa [inspect, Language.withRootMenus, seen, done_] using
            Offer.Refines.pending (inspect language mode term (.root :: rest))
      | cons first more =>
        cases full : language.roots term with
        | nil =>
          have into : first :: more ⊆ ([] : List (E × T)) := by simpa only [seen, full] using sound
          exact False.elim (List.not_mem_nil (into List.mem_cons_self))
        | cons head tail =>
          have into : first :: more ⊆ head :: tail := by simpa only [seen, full] using sound
          simpa [inspect, Language.withRootMenus, seen, full] using
            (Offer.Refines.root (M := M) (F := F) into)

/-- Every finite return against a partial menu has the same value and
ordered history against the full source menu. -/
theorem Evaluates.withRootMenus_sound
    (sound : ∀ t, roots t ⊆ language.roots t)
    (miss : ∀ t, roots t = [] → closed t = true → language.roots t = [] ∧ language.closed t = true)
    {mode : M} {term value : T} {word : List (Item M F)} {history : List E}
    (evaluation : Evaluates (language.withRootMenus roots closed) mode term word history value) :
    Evaluates language mode term word history value := by
  induction evaluation with
  | @value mode term word selected =>
    have menu := inspect_withRootMenus mode term word (sound term) (miss term)
    rw [(inspect_iff ..).mpr selected] at menu
    generalize full : inspect language mode term word = offer at menu
    cases menu
    exact .value ((inspect_iff ..).mp full)
  | @contract mode term word event reduct first more history value selected member _ ih =>
    have menu := inspect_withRootMenus mode term word (sound term) (miss term)
    rw [(inspect_iff ..).mpr selected] at menu
    generalize full : inspect language mode term word = offer at menu
    cases menu with
    | root witnessed => exact .contract ((inspect_iff ..).mp full) (witnessed member) ih
  | @field mode term word sub place rest earlier replacement later value selected _ _ child next =>
    have menu := inspect_withRootMenus mode term word (sound term) (miss term)
    rw [(inspect_iff ..).mpr selected] at menu
    generalize full : inspect language mode term word = offer at menu
    cases menu
    exact .field ((inspect_iff ..).mp full) child next

/-- When a second menu supplies the same root occurrences and settles
the same empty requests, either menu realizes the same guest histories. -/
theorem evaluates_withRootMenus_iff
    (same : ∀ t event, event ∈ roots t ↔ event ∈ language.roots t)
    (settled : ∀ t, roots t = [] → closed t = language.closed t)
    {mode : M} {term value : T} {word : List (Item M F)} {history : List E} :
    Evaluates (language.withRootMenus roots closed) mode term word history value ↔
      Evaluates language mode term word history value := by
  have forward (t : T) : roots t ⊆ language.roots t := fun event member => (same t event).mp member
  have back (t : T) : language.roots t ⊆ roots t := fun event member => (same t event).mpr member
  have empty (t : T) : roots t = [] ↔ language.roots t = [] := by
    simp only [List.eq_nil_iff_forall_not_mem, same]
  constructor
  · intro ran
    exact ran.withRootMenus_sound forward fun t absent done_ =>
      ⟨(empty t).mp absent, (settled t absent).symm.trans done_⟩
  · intro ran
    have reflected := Evaluates.withRootMenus_sound
      (language := language.withRootMenus roots closed) (roots := language.roots) (closed := language.closed)
      back (fun t absent done_ => by
        have none := (empty t).mpr absent
        exact ⟨none, (settled t none).trans done_⟩) ran
    exact reflected

/-! ## Eventual availability of a finite evaluation -/

private theorem eventually_subset {A : Type} (menus : Nat → List A) (entries : List A)
    (covered : ∀ event ∈ entries, ∃ n, ∀ k ≥ n, event ∈ menus k) :
    ∃ n, ∀ k ≥ n, entries ⊆ menus k := by
  induction entries with
  | nil => exact ⟨0,fun _ _ => List.nil_subset _⟩
  | cons event rest ih =>
    obtain ⟨atHead,head⟩ := covered event List.mem_cons_self
    obtain ⟨atRest,tail⟩ := ih (fun e h => covered e (List.mem_cons_of_mem _ h))
    refine ⟨max atHead atRest,fun k ready e member => ?_⟩
    rcases List.mem_cons.mp member with rfl | inRest
    · exact head k ((Nat.le_max_left ..).trans ready)
    · exact tail k ((Nat.le_max_right ..).trans ready) inRest

/-- Every finite strategy evaluation persists from some stage at which its
root witnesses and completed misses are available. The stage menus may
contain additional occurrences. -/
theorem Evaluates.eventually_of_rootMenus
    (menus : Nat → T → List (E × T)) (complete : Nat → T → Bool)
    (cover : ∀ t event, event ∈ language.roots t → ∃ n, ∀ k ≥ n, event ∈ menus k t)
    (settle : ∀ t, language.roots t = [] → language.closed t = true →
      ∃ n, ∀ k ≥ n, menus k t = [] ∧ complete k t = true)
    {mode : M} {term value : T} {word : List (Item M F)} {history : List E}
    (evaluation : Evaluates language mode term word history value) :
    ∃ n, ∀ k ≥ n, Evaluates (language.withRootMenus (menus k) (complete k)) mode term word history value := by
  have offerAt (mode : M) (term : T) (word : List (Item M F)) (out : Offer T M F E)
      (selected : Offers language mode term word out) :
      ∃ n, ∀ k ≥ n, out.Refines (inspect (language.withRootMenus (menus k) (complete k)) mode term word) := by
    obtain ⟨afterReplies,replies⟩ :=
      eventually_subset (fun k => menus k term) (language.roots term) (cover term)
    have misses : ∃ n, ∀ k ≥ n, language.roots term = [] → language.closed term = true →
        menus k term = [] ∧ complete k term = true := by
      by_cases empty : language.roots term = [] ∧ language.closed term = true
      · obtain ⟨n,done⟩ := settle term empty.1 empty.2
        exact ⟨n,fun k ready _ _ => done k ready⟩
      · exact ⟨0,fun _ _ none closed => False.elim (empty ⟨none,closed⟩)⟩
    obtain ⟨afterMiss,miss⟩ := misses
    refine ⟨max afterReplies afterMiss,fun k ready => ?_⟩
    have refineOffer := inspect_withRootMenus
      (language := language.withRootMenus (menus k) (complete k))
      (roots := language.roots) (closed := language.closed) mode term word
      (replies k ((Nat.le_max_left ..).trans ready))
      (miss k ((Nat.le_max_right ..).trans ready))
    change (inspect language mode term word).Refines
      (inspect (language.withRootMenus (menus k) (complete k)) mode term word) at refineOffer
    simpa only [(inspect_iff ..).mpr selected] using refineOffer
  induction evaluation with
  | @value mode term word selected =>
    obtain ⟨n,ready⟩ := offerAt mode term word .value selected
    refine ⟨n,fun k plenty => ?_⟩
    have offer := ready k plenty
    generalize hit : inspect (language.withRootMenus (menus k) (complete k)) mode term word = out at offer
    cases offer
    exact .value ((inspect_iff ..).mp hit)
  | @contract mode term word event reduct first more history value selected member _ ih =>
    obtain ⟨n,ready⟩ := offerAt mode term word _ selected
    obtain ⟨m,next⟩ := ih
    refine ⟨max n m,fun k plenty => ?_⟩
    have offer := ready k ((Nat.le_max_left ..).trans plenty)
    generalize hit : inspect (language.withRootMenus (menus k) (complete k)) mode term word = out at offer
    cases offer with
    | root included =>
      exact .contract ((inspect_iff ..).mp hit) (included member) (next k ((Nat.le_max_right ..).trans plenty))
  | @field mode term word sub place rest earlier replacement later value selected _ _ child next =>
    obtain ⟨n,ready⟩ := offerAt mode term word _ selected
    obtain ⟨m,childDone⟩ := child
    obtain ⟨j,nextDone⟩ := next
    refine ⟨max n (max m j),fun k plenty => ?_⟩
    have offer := ready k ((Nat.le_max_left ..).trans plenty)
    have restReady := (Nat.le_max_right n (max m j)).trans plenty
    generalize hit : inspect (language.withRootMenus (menus k) (complete k)) mode term word = out at offer
    cases offer
    exact .field ((inspect_iff ..).mp hit) (childDone k ((Nat.le_max_left ..).trans restReady))
      (nextDone k ((Nat.le_max_right ..).trans restReady))

/-- Finite authored evaluation can use a root relation with infinitely many
witnesses. The reference meaning uses finite subsets of legal witnesses,
and licenses passing a root only when there is no legal witness at all. -/
theorem evaluates_at_stage_iff
    (legal : T → E × T → Prop) (menus : Nat → T → List (E × T)) (complete : Nat → T → Bool)
    (sound : ∀ k t event, event ∈ menus k t → legal t event)
    (miss : ∀ k t, menus k t = [] → complete k t = true → ∀ event, ¬ legal t event)
    (cover : ∀ t event, legal t event → ∃ n, ∀ k ≥ n, event ∈ menus k t)
    (settle : ∀ t, (∀ event, ¬ legal t event) → ∃ n, ∀ k ≥ n, complete k t = true)
    {mode : M} {term value : T} {word : List (Item M F)} {history : List E} :
    (∃ n, Evaluates (language.withRootMenus (menus n) (complete n)) mode term word history value) ↔
      ∃ found finished,
        (∀ t event, event ∈ found t → legal t event) ∧
        (∀ t, found t = [] → finished t = true → ∀ event, ¬ legal t event) ∧
        Evaluates (language.withRootMenus found finished) mode term word history value := by
  constructor
  · rintro ⟨n,run⟩
    exact ⟨menus n,complete n,sound n,miss n,run⟩
  · rintro ⟨found,finished,witnessed,empty,run⟩
    have allMisses (t) (none : found t = []) (done : finished t = true) :
        ∃ n, ∀ k ≥ n, menus k t = [] ∧ complete k t = true := by
      have absent := empty t none done
      obtain ⟨n,ready⟩ := settle t absent
      exact ⟨n, fun k atLeast => ⟨List.eq_nil_iff_forall_not_mem.mpr
        (fun e member => absent e (sound k t e member)), ready k atLeast⟩⟩
    obtain ⟨n,returns⟩ := run.eventually_of_rootMenus menus complete
      (fun t event member => cover t event (witnessed t event member)) allMisses
    exact ⟨n,returns n (Nat.le_refl _)⟩

#print axioms Evaluates.withRootMenus_sound
#print axioms evaluates_at_stage_iff

private def rootBeforeReturn : Language Bool Unit Unit Unit where
  word _ _ := [.root]
  locate _ _ := none
  readback absent := by cases absent
  hasHead _ _ := false
  roots term := if term then [] else [((), true)]
  closed _ := true
  accepts _ _ := true

example : inspect rootBeforeReturn () true [.root] = .value := rfl

example : inspect (rootBeforeReturn.withRootMenus (fun _ => []) (fun _ => false)) () false [.root] =
    .pending := rfl

end Mettapedia.GSLT.Control.LocalStrategy
