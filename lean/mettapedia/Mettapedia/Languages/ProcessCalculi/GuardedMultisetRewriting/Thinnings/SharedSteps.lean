module

public import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Step
public import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.Matching

/-!
# Running on thinned shared terms gives exactly the results of running on trees

A configuration of shared terms is a canonical store and a bag of references into it; it stands
for the bag of trees the references unfold to. **A shared step** (`SharedStep`) does everything on
references: it matches the gather patterns with `matchR` (taking nodes apart with `view`, comparing
repeated variables by pointer equality), finds each check's matches by matching every reference
of the bag, and builds the produced terms in the store with `instR`. Matching and checking only
read the store; only building the produced terms writes it.

**The theorem** (`sharedStep_sound`, `sharedStep_complete`): for the binding-tree term layer
(`treeLayer`), a shared step from a configuration is exactly a step (`Step`, the two-line law) of
the bag of trees it stands for, obtained by instantiating
`SharedStoreRefinement.RefStoreSpec.sharedStep_{sound,complete}`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources

variable {Head : Type} {V : Type} [DecidableEq V] [DecidableEq Head]

/-! ## Lists of patterns -/

/-- Match a list of patterns against a list of references, one after another. -/
def matchListR : List (TreePat Head V) → Store Head → Subst V Ref → List Ref → Option (Subst V Ref)
  | [], _, σ, [] => some σ
  | p :: ps, St, σ, r :: rs => (matchR p St σ r).bind fun σ' => matchListR ps St σ' rs
  | [], _, _, _ :: _ => none
  | _ :: _, _, _, [] => none

/-- Match a list of patterns against a list of trees, one after another. -/
def matchListT : List (TreePat Head V) → Subst V (Term Head) → List (Term Head) →
    Option (Subst V (Term Head)) :=
  SharedStoreRefinement.matchListTWith (matchT (Head := Head) (V := V))

/-- Build a list of templates in the store. -/
def instListR : List (TreePat Head V) → Store Head → Subst V Ref → Store Head × Option (List Ref) :=
  SharedStoreRefinement.instListWith (instR (Head := Head) (V := V))

theorem matchT_iff_step (p : TreePat Head V) (σ τ : Subst V (Term Head)) (t : Term Head) :
    matchT p σ t = some τ ↔ (treeLayer (Head := Head) (V := V)).Step σ p t τ := by
  constructor
  · intro h
    obtain ⟨grow, only, inst⟩ := matchT_sound p σ τ t h
    exact ⟨grow, only, ⟨t, inst, rfl⟩⟩
  · intro step
    obtain ⟨u, inst, e⟩ := step.solves
    have e' : u = t := e
    subst e'
    exact matchT_complete p σ τ u step.extends_ step.only inst

/-- **Matching a list is a chain of steps.** -/
theorem matchListT_iff_chain
    (ps : List (TreePat Head V)) (σ υ : Subst V (Term Head)) (ts : List (Term Head)) :
    matchListT ps σ ts = some υ ↔ StepChain (treeLayer (Head := Head) (V := V)) σ ps ts υ :=
  SharedStoreRefinement.matchListTWith_iff_chain (treeLayer (Head := Head) (V := V))
    matchT matchT_iff_step ps σ υ ts

/-- **Matching a list on shared terms is matching it on trees.** -/
theorem matchListR_spec : ∀ (ps : List (TreePat Head V)) (St : Store Head) (σ : Subst V Ref)
    (rs : List Ref), Canonical St → CanonSubst St σ → (∀ r ∈ rs, CanonRef St r) →
    MatchROk St (matchListR ps St σ rs) (matchListT ps (unfoldSubst St σ) (rs.map (unfold St)))
  | [], St, σ, [], _, hσ, _ => by
      simp only [matchListR, matchListT, List.map_nil]
      exact ⟨fun τ h => by cases h; exact hσ, rfl⟩
  | [], _, _, _ :: _, _, _, _ => by
      simp only [matchListR, matchListT, List.map_cons]
      exact ⟨fun τ h => (by cases h), rfl⟩
  | _ :: _, _, _, [], _, _, _ => by
      simp only [matchListR, matchListT, List.map_nil]
      exact ⟨fun τ h => (by cases h), rfl⟩
  | p :: ps, St, σ, r :: rs, canon, hσ, hrs => by
      have hr : CanonRef St r := hrs r (by simp)
      obtain ⟨hres1, eq1⟩ := matchR_spec p St σ r canon hσ hr
      simp only [matchListR, List.map_cons, matchListT, SharedStoreRefinement.matchListTWith]
      cases h1 : matchR p St σ r with
      | none =>
          rw [h1] at eq1; simp only [Option.map_none] at eq1; rw [← eq1]
          exact ⟨fun τ h => (by cases h), rfl⟩
      | some σ' =>
          rw [h1] at eq1 hres1; simp only [Option.map_some] at eq1
          rw [← eq1, Option.bind_some, Option.bind_some]
          exact matchListR_spec ps St σ' rs canon (hres1 σ' rfl) fun x m => hrs x (by simp [m])

/-- **Building a list of templates on shared terms is instantiating it on trees.** -/
theorem instListR_spec (ps : List (TreePat Head V)) (St : Store Head) (σ : Subst V Ref)
    (canon : Canonical St) (hσ : CanonSubst St σ) :
    St <+: (instListR ps St σ).1 ∧ Canonical (instListR ps St σ).1 ∧
      (∀ rs, (instListR ps St σ).2 = some rs → ∀ r ∈ rs, CanonRef (instListR ps St σ).1 r) ∧
      (instListR ps St σ).2.map (List.map (unfold (instListR ps St σ).1)) =
        instTemplate (treeLayer (Head := Head) (V := V)) (unfoldSubst St σ) ps :=
  SharedStoreRefinement.instListWith_spec (treeLayer (Head := Head) (V := V))
    (· <+: ·) List.prefix_refl List.IsPrefix.trans Canonical CanonRef CanonSubst unfold
    (fun _ g hr => hr.prefix g)
    (fun _ g h => h.prefix g)
    (fun ca g hr => unfold_prefix ca.topo g hr.valid)
    (fun ca g h => unfoldSubst_prefix ca.topo g h)
    instR (fun p st τ c hτ => instR_spec p st τ c hτ)
    ps St σ canon hσ

/-! ## Bags of references -/

omit [DecidableEq V] [DecidableEq Head] in
theorem map_eq_add {α β : Type*} (f : α → β) :
    ∀ (a : Multiset β) (s : Multiset α) (b : Multiset β), s.map f = a + b →
      ∃ s₁ s₂, s = s₁ + s₂ ∧ s₁.map f = a ∧ s₂.map f = b :=
  SharedStoreRefinement.map_eq_add f

omit [DecidableEq V] [DecidableEq Head] in
theorem exists_list_of_map {α β : Type*} (f : α → β) :
    ∀ (ts : List β) (m : Multiset α), m.map f = (ts : Multiset β) →
      ∃ l : List α, (l : Multiset α) = m ∧ l.map f = ts :=
  SharedStoreRefinement.exists_list_of_map f

omit [DecidableEq V] [DecidableEq Head] in
theorem forall₂_split {α β : Type*} {R : α → β → Prop} :
    ∀ {a b : List α} {c d : List β}, List.Forall₂ R (a ++ b) (c ++ d) → a.length = c.length →
      List.Forall₂ R a c ∧ List.Forall₂ R b d :=
  SharedStoreRefinement.forall₂_split

/-! ## Shared steps -/

omit [DecidableEq V] [DecidableEq Head] in
/-- The trees a bag of references stands for. -/
def trees (St : Store Head) (bag : Multiset Ref) : Multiset (Term Head) := bag.map (unfold St)

/-- **A shared step**: match the gathers on references (`takenR` are taken; `readR` are read, one
per read pattern, and may repeat), keep the read references once in the bag (`keptR`), find each
check's matches by matching references, and build the produced terms in the store. Matching and
checking read the store `St`; only building writes, giving `St'`. -/
def SharedStep (r : Rule V (Term Head) (TreePat Head V)) (St : Store Head) (bag : Multiset Ref)
    (St' : Store Head) (bag' : Multiset Ref) : Prop :=
  ∃ (σ : Subst V Ref) (rest keptR : Multiset Ref) (takenR readR madeR : List Ref),
    takenR.length = r.take.length ∧ bag = rest + takenR + keptR ∧
    keptR ≤ (readR : Multiset Ref) ∧ (∀ x ∈ readR, x ∈ keptR) ∧
    matchListR (r.take ++ r.read) St (fun _ => none) (takenR ++ readR) = some σ ∧
    (∀ c ∈ r.checks, c.holds (unfoldSubst St σ)
      ((bag.filter fun x => (matchR c.pattern St σ x).isSome).map (unfold St))) ∧
    instListR r.produce St σ = (St', some madeR) ∧
    bag' = rest + keptR + madeR

/-- The matches of a check, found on references, unfold to the matches among the trees. -/
theorem matchesIn_shared {St : Store Head} (canon : Canonical St) {σ : Subst V Ref}
    (hσ : CanonSubst St σ) (q : TreePat Head V) {bag : Multiset Ref}
    (hbag : ∀ x ∈ bag, CanonRef St x) :
    (bag.filter fun x => (matchR q St σ x).isSome).map (unfold St) =
      matchesIn (treeLayer (Head := Head) (V := V)) (unfoldSubst St σ) q (bag.map (unfold St)) :=
  SharedStoreRefinement.matchesIn_of_refMatch (treeLayer (Head := Head) (V := V))
    treeMatcher treeMatcher_sound treeMatcher_complete unfold matchT (fun _ _ _ => rfl)
    St σ q bag (fun x => matchR q St σ x) fun x mem =>
      ⟨_, (matchR_spec q St σ x canon hσ (hbag x mem)).2⟩

omit [DecidableEq V] [DecidableEq Head] in
theorem trees_prefix {St St' : Store Head} (topo : Topo St) (grow : St <+: St') {bag : Multiset Ref}
    (hbag : ∀ x ∈ bag, CanonRef St x) : trees St' bag = trees St bag :=
  Multiset.map_congr rfl fun x m => unfold_prefix topo grow (hbag x m).valid

omit [DecidableEq V] [DecidableEq Head] in
theorem unfoldSubst_none (St : Store Head) :
    unfoldSubst St (fun _ => none : Subst V Ref) = fun _ => none := by
  funext v; simp [unfoldSubst]

private def thinningsStoreSpec :
    SharedStoreRefinement.RefStoreSpec (treeLayer (Head := Head) (V := V)) (Store Head) Ref where
  Grow := (· <+: ·)
  grow_trans := List.IsPrefix.trans
  Canon := Canonical
  ValidRef := CanonRef
  ValidSubst := CanonSubst
  unfold := unfold
  defaultRef := ⟨[], 0⟩
  validRef_grow _ g hr := hr.prefix g
  unfold_grow ca g hr := unfold_prefix ca.topo g hr.valid
  matchListR ps st σ rs := (st, matchListR ps st σ rs)
  checkMatch q st σ x := (matchR q st σ x).isSome
  instListR := instListR
  RuleOK _ := True
  matchListR_spec r _ st rs canon hrs := by
    obtain ⟨hres, eq⟩ :=
      matchListR_spec (r.take ++ r.read) st (fun _ => none) rs canon (fun _ _ h => by cases h) hrs
    rw [unfoldSubst_none] at eq
    refine ⟨List.prefix_refl st, canon, hres, fun σ hσ => ?_, fun σT hchain => ?_⟩
    · dsimp only at hσ; rw [hσ, Option.map_some] at eq
      exact (matchListT_iff_chain _ _ _ _).mp eq.symm
    · rw [(matchListT_iff_chain _ _ _ _).mpr hchain] at eq
      cases h : matchListR (r.take ++ r.read) st (fun _ => none) rs with
      | none => rw [h] at eq; simp at eq
      | some σ => rw [h] at eq; simp only [Option.map_some, Option.some.injEq] at eq; exact ⟨σ, rfl, eq⟩
  checkMatch_spec _ _ c _ st σ bag canon hσ hbag := matchesIn_shared canon hσ c.pattern hbag
  instListR_spec ps st σ canon hσ := instListR_spec ps st σ canon hσ

private theorem sharedStep_iff_spec {r : Rule V (Term Head) (TreePat Head V)}
    {St St' : Store Head} {bag bag' : Multiset Ref} :
    SharedStep r St bag St' bag' ↔
      (thinningsStoreSpec (Head := Head) (V := V)).SharedStep r St bag St' bag' := by
  constructor
  · rintro ⟨σ, rest, keptR, takenR, readR, madeR, lenT, hbag, hle, hread, hmatch, hchecks, hinst, hbag'⟩
    exact ⟨St, σ, rest, keptR, takenR, readR, madeR, lenT, hbag, hle, hread,
      by simp [thinningsStoreSpec, hmatch], hchecks, hinst, hbag'⟩
  · rintro ⟨St₁, σ, rest, keptR, takenR, readR, madeR, lenT, hbag, hle, hread, hmatch, hchecks, hinst, hbag'⟩
    simp only [thinningsStoreSpec, Prod.mk.injEq] at hmatch
    obtain ⟨rfl, hmatch⟩ := hmatch
    exact ⟨σ, rest, keptR, takenR, readR, madeR, lenT, hbag, hle, hread, hmatch, hchecks, hinst, hbag'⟩

/-- **Every shared step is a step of the trees**, and the store only grows and stays canonical. -/
theorem sharedStep_sound {r : Rule V (Term Head) (TreePat Head V)} {St St' : Store Head}
    {bag bag' : Multiset Ref} (canon : Canonical St) (hbag : ∀ x ∈ bag, CanonRef St x)
    (step : SharedStep r St bag St' bag') :
    St <+: St' ∧ Canonical St' ∧ (∀ x ∈ bag', CanonRef St' x) ∧
      Step (treeLayer (Head := Head) (V := V)) r (trees St bag) (trees St' bag') :=
  (thinningsStoreSpec (Head := Head) (V := V)).sharedStep_sound trivial canon hbag
    (sharedStep_iff_spec.mp step)

/-- **Every step of the trees is the unfolding of a shared step.** -/
theorem sharedStep_complete {r : Rule V (Term Head) (TreePat Head V)} {St : Store Head}
    {bag : Multiset Ref} (canon : Canonical St) (hbag : ∀ x ∈ bag, CanonRef St x)
    {M' : Multiset (Term Head)} (step : Step (treeLayer (Head := Head) (V := V)) r (trees St bag) M') :
    ∃ St' bag', SharedStep r St bag St' bag' ∧ trees St' bag' = M' := by
  obtain ⟨St', bag', hstep, htrees⟩ :=
    (thinningsStoreSpec (Head := Head) (V := V)).sharedStep_complete trivial canon hbag step
  exact ⟨St', bag', sharedStep_iff_spec.mpr hstep, htrees⟩

end Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
