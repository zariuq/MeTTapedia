module

public import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Step
public import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.SharedTerms.Matching

/-!
# Running on shared terms gives exactly the results of running on trees

A configuration of shared terms is a canonical store and a bag of references into it; it stands
for the bag of trees the references unfold to. **A shared step** (`SharedStep`) does everything on
references: it matches the gather patterns with `matchR` (taking nodes apart with `view`, comparing
repeated variables by pointer equality), finds each check's matches by matching every reference
of the bag, and builds the produced terms in the store with `instR`.

**The theorem** (`sharedStep_sound`, `sharedStep_complete`): for the binding-tree term layer
(`treeLayer`), a shared step from a configuration is exactly a step (`Step`, the two-line law) of
the bag of trees it stands for, obtained by instantiating the store-generic refinement theorem
`SharedStoreRefinement.RefStoreSpec.sharedStep_{sound,complete}`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources
open SharedTerms

variable {Head : Type} {V : Type} [DecidableEq V] [DecidableEq Head]

/-! ## Lists of patterns -/

/-- Match a list of patterns against a list of references, one after another. -/
def matchListR : List (TreePat Head V) → Store Head → Subst V Ref → List Ref →
    Store Head × Option (Subst V Ref)
  | [], St, σ, [] => (St, some σ)
  | p :: ps, St, σ, r :: rs =>
      match matchR p St σ r with
      | (St1, some σ') => matchListR ps St1 σ' rs
      | (St1, none) => (St1, none)
  | [], St, _, _ :: _ => (St, none)
  | _ :: _, St, _, [] => (St, none)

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
    MatchROk St (matchListR ps St σ rs).1 (matchListR ps St σ rs).2
      (matchListT ps (unfoldSubst St σ) (rs.map (unfold St)))
  | [], St, σ, [], canon, hσ, _ => by
      simp only [matchListR, matchListT, List.map_nil]
      exact ⟨List.prefix_refl St, canon, fun τ h => by cases h; exact hσ, rfl⟩
  | [], St, _, _ :: _, canon, _, _ => by
      simp only [matchListR, matchListT, List.map_cons]
      exact ⟨List.prefix_refl St, canon, fun τ h => (by cases h), rfl⟩
  | _ :: _, St, _, [], canon, _, _ => by
      simp only [matchListR, matchListT, List.map_nil]
      exact ⟨List.prefix_refl St, canon, fun τ h => (by cases h), rfl⟩
  | p :: ps, St, σ, r :: rs, canon, hσ, hrs => by
      have hr : CanonRef St r := hrs r (by simp)
      obtain ⟨grow1, canon1, hres1, eq1⟩ := matchR_spec p St σ r canon hσ hr
      have unfoldL : matchListR (p :: ps) St σ (r :: rs) =
          (match matchR p St σ r with
            | (St1, some σ') => matchListR ps St1 σ' rs
            | (St1, none) => (St1, none)) := by
        simp only [matchListR]
      rw [unfoldL]
      simp only [List.map_cons, matchListT, SharedStoreRefinement.matchListTWith]
      generalize matchR p St σ r = res at grow1 canon1 hres1 eq1 ⊢
      obtain ⟨St1, res⟩ := res
      dsimp only at grow1 canon1 hres1 eq1 ⊢
      cases res with
      | none =>
          dsimp only; simp only [Option.map_none] at eq1; rw [← eq1]
          exact ⟨grow1, canon1, fun τ h => (by cases h), rfl⟩
      | some σ' =>
          dsimp only; simp only [Option.map_some] at eq1; rw [← eq1, Option.bind_some]
          have hrs1 : ∀ x ∈ rs, CanonRef St1 x := fun x m => (hrs x (by simp [m])).prefix canon.topo grow1
          obtain ⟨grow2, canon2, hres2, eq2⟩ := matchListR_spec ps St1 σ' rs canon1 (hres1 σ' rfl) hrs1
          refine ⟨grow1.trans grow2, canon2, hres2, ?_⟩
          rw [eq2]
          congr 1
          exact List.map_congr_left fun x m => unfold_prefix canon.topo grow1 (hrs x (by simp [m])).valid

/-- **Building a list of templates on shared terms is instantiating it on trees.** -/
theorem instListR_spec (ps : List (TreePat Head V)) (St : Store Head) (σ : Subst V Ref)
    (canon : Canonical St) (hσ : CanonSubst St σ) :
    St <+: (instListR ps St σ).1 ∧ Canonical (instListR ps St σ).1 ∧
      (∀ rs, (instListR ps St σ).2 = some rs → ∀ r ∈ rs, CanonRef (instListR ps St σ).1 r) ∧
      (instListR ps St σ).2.map (List.map (unfold (instListR ps St σ).1)) =
        instTemplate (treeLayer (Head := Head) (V := V)) (unfoldSubst St σ) ps :=
  SharedStoreRefinement.instListWith_spec (treeLayer (Head := Head) (V := V))
    (· <+: ·) List.prefix_refl List.IsPrefix.trans Canonical CanonRef CanonSubst unfold
    (fun ca g hr => hr.prefix ca.topo g)
    (fun ca g h => h.prefix ca.topo g)
    (fun ca g hr => unfold_prefix ca.topo g hr.valid)
    (fun ca g h => unfoldSubst_prefix ca.topo g h)
    instR (fun p st τ c hτ => instR_spec p st τ c hτ)
    ps St σ canon hσ

/-! ## Bags of references -/

theorem map_eq_add {α β : Type*} (f : α → β) :
    ∀ (a : Multiset β) (s : Multiset α) (b : Multiset β), s.map f = a + b →
      ∃ s₁ s₂, s = s₁ + s₂ ∧ s₁.map f = a ∧ s₂.map f = b :=
  SharedStoreRefinement.map_eq_add f

theorem exists_list_of_map {α β : Type*} (f : α → β) :
    ∀ (ts : List β) (m : Multiset α), m.map f = (ts : Multiset β) →
      ∃ l : List α, (l : Multiset α) = m ∧ l.map f = ts :=
  SharedStoreRefinement.exists_list_of_map f

theorem forall₂_split {α β : Type*} {R : α → β → Prop} :
    ∀ {a b : List α} {c d : List β}, List.Forall₂ R (a ++ b) (c ++ d) → a.length = c.length →
      List.Forall₂ R a c ∧ List.Forall₂ R b d :=
  SharedStoreRefinement.forall₂_split

/-! ## Shared steps -/

/-- The trees a bag of references stands for. -/
def trees (St : Store Head) (bag : Multiset Ref) : Multiset (Term Head) := bag.map (unfold St)

/-- **A shared step**: match the gathers on references (`takenR` are taken; `readR` are read, one
per read pattern, and may repeat), keep the read references once in the bag (`keptR`), find each
check's matches by matching references, and build the produced terms in the store. -/
def SharedStep (r : Rule V (Term Head) (TreePat Head V)) (St : Store Head) (bag : Multiset Ref)
    (St' : Store Head) (bag' : Multiset Ref) : Prop :=
  ∃ (σ : Subst V Ref) (rest keptR : Multiset Ref) (takenR readR madeR : List Ref) (St₁ : Store Head),
    takenR.length = r.take.length ∧ bag = rest + takenR + keptR ∧
    keptR ≤ (readR : Multiset Ref) ∧ (∀ x ∈ readR, x ∈ keptR) ∧
    matchListR (r.take ++ r.read) St (fun _ => none) (takenR ++ readR) = (St₁, some σ) ∧
    (∀ c ∈ r.checks, c.holds (unfoldSubst St₁ σ)
      ((bag.filter fun x => (matchR c.pattern St₁ σ x).2.isSome).map (unfold St₁))) ∧
    instListR r.produce St₁ σ = (St', some madeR) ∧
    bag' = rest + keptR + madeR

/-- The matches of a check, found on references, unfold to the matches among the trees. -/
theorem matchesIn_shared {St : Store Head} (canon : Canonical St) {σ : Subst V Ref}
    (hσ : CanonSubst St σ) (q : TreePat Head V) {bag : Multiset Ref}
    (hbag : ∀ x ∈ bag, CanonRef St x) :
    (bag.filter fun x => (matchR q St σ x).2.isSome).map (unfold St) =
      matchesIn (treeLayer (Head := Head) (V := V)) (unfoldSubst St σ) q (bag.map (unfold St)) :=
  SharedStoreRefinement.matchesIn_of_refMatch (treeLayer (Head := Head) (V := V))
    treeMatcher treeMatcher_sound treeMatcher_complete unfold matchT (fun _ _ _ => rfl)
    St σ q bag (fun x => (matchR q St σ x).2) fun x mem =>
      ⟨_, (matchR_spec q St σ x canon hσ (hbag x mem)).2.2.2⟩

omit [DecidableEq Head] in
theorem trees_prefix {St St' : Store Head} (topo : Topo St) (grow : St <+: St') {bag : Multiset Ref}
    (hbag : ∀ x ∈ bag, CanonRef St x) : trees St' bag = trees St bag :=
  Multiset.map_congr rfl fun x m => unfold_prefix topo grow (hbag x m).valid

omit [DecidableEq V] [DecidableEq Head] in
theorem unfoldSubst_none (St : Store Head) :
    unfoldSubst St (fun _ => none : Subst V Ref) = fun _ => none := by
  funext v; simp [unfoldSubst]

private def shiftsStoreSpec :
    SharedStoreRefinement.RefStoreSpec (treeLayer (Head := Head) (V := V)) (Store Head) Ref where
  Grow := (· <+: ·)
  grow_trans := List.IsPrefix.trans
  Canon := Canonical
  ValidRef := CanonRef
  ValidSubst := CanonSubst
  unfold := unfold
  defaultRef := ⟨0, 0⟩
  validRef_grow ca g hr := hr.prefix ca.topo g
  unfold_grow ca g hr := unfold_prefix ca.topo g hr.valid
  matchListR := matchListR
  checkMatch q st σ x := (matchR q st σ x).2.isSome
  instListR := instListR
  RuleOK _ := True
  matchListR_spec r _ st rs canon hrs := by
    obtain ⟨grow, canon₁, hres, eq⟩ :=
      matchListR_spec (r.take ++ r.read) st (fun _ => none) rs canon (fun _ _ h => by cases h) hrs
    rw [unfoldSubst_none] at eq
    refine ⟨grow, canon₁, hres, fun σ hσ => ?_, fun σT hchain => ?_⟩
    · rw [hσ, Option.map_some] at eq
      exact (matchListT_iff_chain _ _ _ _).mp eq.symm
    · rw [(matchListT_iff_chain _ _ _ _).mpr hchain] at eq
      cases h : (matchListR (r.take ++ r.read) st (fun _ => none) rs).2 with
      | none => rw [h] at eq; simp at eq
      | some σ => rw [h] at eq; simp only [Option.map_some, Option.some.injEq] at eq; exact ⟨σ, rfl, eq⟩
  checkMatch_spec _ _ c _ st σ bag canon hσ hbag := matchesIn_shared canon hσ c.pattern hbag
  instListR_spec ps st σ canon hσ := instListR_spec ps st σ canon hσ

private theorem sharedStep_iff_spec {r : Rule V (Term Head) (TreePat Head V)}
    {St St' : Store Head} {bag bag' : Multiset Ref} :
    SharedStep r St bag St' bag' ↔
      (shiftsStoreSpec (Head := Head) (V := V)).SharedStep r St bag St' bag' :=
  ⟨fun ⟨σ, rest, keptR, takenR, readR, madeR, St₁, h⟩ => ⟨St₁, σ, rest, keptR, takenR, readR, madeR, h⟩,
   fun ⟨St₁, σ, rest, keptR, takenR, readR, madeR, h⟩ => ⟨σ, rest, keptR, takenR, readR, madeR, St₁, h⟩⟩

/-- **Every shared step is a step of the trees**, and the store only grows and stays canonical. -/
theorem sharedStep_sound {r : Rule V (Term Head) (TreePat Head V)} {St St' : Store Head}
    {bag bag' : Multiset Ref} (canon : Canonical St) (hbag : ∀ x ∈ bag, CanonRef St x)
    (step : SharedStep r St bag St' bag') :
    St <+: St' ∧ Canonical St' ∧ (∀ x ∈ bag', CanonRef St' x) ∧
      Step (treeLayer (Head := Head) (V := V)) r (trees St bag) (trees St' bag') :=
  (shiftsStoreSpec (Head := Head) (V := V)).sharedStep_sound trivial canon hbag
    (sharedStep_iff_spec.mp step)

/-- **Every step of the trees is the unfolding of a shared step.** -/
theorem sharedStep_complete {r : Rule V (Term Head) (TreePat Head V)} {St : Store Head}
    {bag : Multiset Ref} (canon : Canonical St) (hbag : ∀ x ∈ bag, CanonRef St x)
    {M' : Multiset (Term Head)} (step : Step (treeLayer (Head := Head) (V := V)) r (trees St bag) M') :
    ∃ St' bag', SharedStep r St bag St' bag' ∧ trees St' bag' = M' := by
  obtain ⟨St', bag', hstep, htrees⟩ :=
    (shiftsStoreSpec (Head := Head) (V := V)).sharedStep_complete trivial canon hbag step
  exact ⟨St', bag', sharedStep_iff_spec.mpr hstep, htrees⟩

end Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting
