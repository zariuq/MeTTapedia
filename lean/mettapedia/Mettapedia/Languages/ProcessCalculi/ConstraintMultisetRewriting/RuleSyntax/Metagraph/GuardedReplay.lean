module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressedLicences
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Locality

/-! # Rechecking a guarded rule after parts have changed
Re-exposure after an inner edit may change an ancestor label, eligibility
of sibling ports, or the presence of a new match. The touched set covers
these changes; it is not the previous list of successful probes. Freshness
and resource availability are still checked. This result is for unchanged
entry knowledge and does not transfer across arbitrary tells. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Interface RulePositions Publication
variable {Obj O : Type} [DecidableEq O] {H : Obj → Obj → Type}
    (X : Frames (@Values Obj) H) {E : Extensions H} {P : Program (@Values Obj)}

private theorem zip_values {A I V : Type} (ps : List A) (is_ : List I) (f g : I → V)
    (same : ∀ i ∈ is_, f i = g i) :
    ps.zipWith (fun p i => (p,f i)) is_ = ps.zipWith (fun p i => (p,g i)) is_ := by
  induction ps generalizing is_ with
  | nil => rfl
  | cons p ps ih =>
    cases is_ with
    | nil => rfl
    | cons i is_ => simp [List.zipWith,same i (.head _),ih is_ (fun _ hm => same _ (.tail _ hm))]

def entered (m : Policy) (a : Obj) (k : EquationStore Tree) (store : Store O) : State (@Values Obj) (Slot O) :=
  expose m ⟨a,k,store.live,store.label⟩

set_option backward.isDefEq.respectTransparency false in
theorem replay_core (m : Policy) (a : Obj) (k : EquationStore Tree) (old new_ : Store O)
    (f : Firing (Slot O) E P a) (touch : Set (Slot O)) :
    let l := entered m a k old
    let r := entered m a k new_
    f.Admits X l → f.Fresh X r → RootCommit.validate r.present f.selection = true →
    (∀ i ∈ f.selection.taken ++ f.selection.read, f.row X l i = f.row X r i) →
    (∀ i ∉ touch, (i ∈ l.present ↔ i ∈ r.present) ∧ (i ∈ l.present → f.row X l i = f.row X r i)) →
    (∀ b (σ : H (E.target f.ext) b), X.Models σ (f.information X l) →
      ∀ p ∈ f.queryPatterns X, ∀ i ∈ touch,
      (i ∈ l.present → ¬ X.E (X.act σ p) (X.act σ (f.row X l i))) ∧
      (i ∈ r.present → ¬ X.E (X.act σ p) (X.act σ (f.row X r i)))) →
    f.Admits X r := by
  intro l r admitted fresh valid selected rest misses
  have info : f.information X l = f.information X r := by
    unfold Firing.information Firing.matching
    rw [zip_values _ f.selection.taken _ (f.row X r) (fun _ hm => selected _ (List.mem_append_left _ hm)),
      zip_values _ f.selection.read _ (f.row X r) (fun _ hm => selected _ (List.mem_append_right _ hm))]
    rfl
  refine ⟨⟨fresh,admitted.1.2⟩,(RootCommit.validate_iff ..).mp valid,info ▸ admitted.2.2.1,?_⟩
  intro b σ model
  have prev := info.symm ▸ model
  obtain ⟨checks,collects⟩ := admitted.2.2.2 b σ prev
  have stable (p : Tree) (tested : p ∈ f.queryPatterns X) :
      matchesAt X σ (f.row X l) l.present p = matchesAt X σ (f.row X r) r.present p :=
    reuse_matches X σ p _ _ _ _ touch rest (fun i hi => (misses b σ prev p tested i hi).1)
      (fun i hi => (misses b σ prev p tested i hi).2)
  constructor
  · intro test member
    have oldCheck := checks test member
    cases test with
    | equal => exact oldCheck
    | predicate mode p =>
      apply (checkHolds_predicate_iff X σ (f.row X r) r.present mode p).mpr
      exact (stable p (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,member,rfl⟩))) ▸
        (checkHolds_predicate_iff X σ (f.row X l) l.present mode p).mp oldCheck
    | count p n =>
      change (matchesAt _ _ _ _ _).card = n
      rw [← stable p (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,member,rfl⟩))]
      exact oldCheck
  · intro entry member
    rw [← stable entry.1 (List.mem_append_right _ (List.of_mem_zip member).1)]
    exact collects entry member
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains
