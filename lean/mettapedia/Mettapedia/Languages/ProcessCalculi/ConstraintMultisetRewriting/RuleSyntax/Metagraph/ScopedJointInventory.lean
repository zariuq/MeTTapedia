module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedJointRule

/-! # Names in live constraints and issued requests
A delayed exclusion can be the last reference to an activation. Inventory
the original terms (not the solver's private helper family). Keep names in
an observed guard request too, even if neither of its terms is published. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Activations
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ScopedOpening (Ext)
open ScopedOpening.Activation (decl Names key)
open ScopedOpening.Export (action mapKey fixed_term)
variable {S : Signature} {L C : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
local notation "D" => decl locals captures

def owners (xs : List (Names L C)) : Finset Nat :=
  ContextualScopeSupport.names (ContextualScopeSupport.activeScopes (fun _ => ∅)) xs
def obsNames (t : Observation S D) := owners (support t.2.2)
def queryNames (q : Query D) := obsNames q.1 ∪ obsNames q.2
def namesIn {A : Type} (f : A → Finset Nat) : List A → Finset Nat
  | [] => ∅
  | a::as_ => f a ∪ namesIn f as_
def factNames (K : Facts D) := namesIn queryNames K.equal ∪ namesIn queryNames K.apart
def reqNames (req : Cut.Request D) := factNames req.matching ∪ factNames req.tells ∪ namesIn (fun g => queryNames g.2) req.guards

theorem member_names {A : Type} (f : A → Finset Nat) (xs : List A) (n : Nat) :
    n ∈ namesIn f xs ↔ ∃ x ∈ xs, n ∈ f x := by
  induction xs with
  | nil => simp [namesIn]
  | cons x xs ih => simp [namesIn,ih]

theorem owner {xs : List (Names L C)} {n : Nat} :
    n ∈ owners xs ↔ ∃ l, key n l ∈ xs := by
  rw [owners,ContextualScopeSupport.mem_names]
  constructor
  · rintro ⟨x,mem,scope⟩
    cases x with
    | inr _ => exact False.elim (Finset.notMem_empty _ scope)
    | inl v =>
      obtain ⟨m,l⟩ := v
      obtain rfl : n=m := Finset.mem_singleton.mp scope
      exact ⟨l,mem⟩
  · rintro ⟨l,h⟩; exact ⟨key n l,h,Finset.mem_singleton_self _⟩

private theorem fixed_obs (π : Equiv.Perm Nat) (o : Observation S D)
    (fix_ : ∀ n ∈ obsNames o, π n=n) : instantiateObservation (action π) o=o := by
  obtain ⟨Γ,s,t⟩ := o
  apply congrArg observe
  apply fixed_term; rintro (⟨n,k⟩|c) member
  · simp [mapKey,fix_ n (owner.mpr ⟨k,member⟩)]
  · rfl

theorem fixed_facts (π : Equiv.Perm Nat) (K : Facts D) (fix_ : NameAlignment.Fixes π (factNames K)) :
    renameFacts π K=K := by
  have probs (xs : ContextualResidual.Problem D) (bounded : namesIn queryNames xs ⊆ factNames K) :
      ContextualResidual.mapProblem (action π) xs=xs := by
    unfold ContextualResidual.mapProblem
    apply List.map_congr_left (g:=id) _ |>.trans (List.map_id _)
    intro q found
    have localFix (n) (hit : n ∈ queryNames q) := fix_ n (bounded ((member_names ..).mpr ⟨q,found,hit⟩))
    exact Prod.ext (fixed_obs π q.1 (fun n h => localFix n (Finset.mem_union_left _ h)))
      (fixed_obs π q.2 (fun n h => localFix n (Finset.mem_union_right _ h)))
  rcases K with ⟨e,a⟩
  exact congrArg₂ Facts.mk (probs e (Finset.subset_union_left ..)) (probs a (Finset.subset_union_right ..))

private theorem obs_image (π : Equiv.Perm Nat) (o : Observation S D) {n : Nat}
    (mem : n ∈ obsNames (instantiateObservation (action π) o)) : π.symm n ∈ obsNames o := by
  obtain ⟨Γ,s,t⟩ := o
  obtain ⟨l,inImage⟩ := owner.mp mem
  have allowed := bounded_instantiate (fun v => ∃ k ∈ support t, mapKey π k=v) (action π) t (by
    intro k hit x hx
    rw [action,support_reindex] at hx
    exact ⟨k,hit,(List.mem_singleton.mp hx).symm⟩) (key n l) inImage
  obtain ⟨k,hit,img⟩ := allowed
  cases k with
  | inr _ => cases img
  | inl v =>
    obtain ⟨m,k⟩ := v
    have eq : π m=n := congrArg Mettapedia.Logic.LP.ScopedVar.scope (Sum.inl.inj img)
    apply owner.mpr; refine ⟨k,?_⟩; rw [← eq,Equiv.symm_apply_apply]; exact hit

theorem names_append {A : Type} (f : A → Finset Nat) (a b : List A) :
    namesIn f (a++b)=namesIn f a ∪ namesIn f b := by induction a <;> simp [namesIn, *, Finset.union_assoc]

theorem full_bound (K : Facts D) (req : Cut.Request D) {F : Finset Nat}
    (hK : factNames K ⊆ F) (hr : reqNames req ⊆ F) : factNames (Cut.full K req) ⊆ F := by
  intro n mem
  simp only [factNames,Cut.full,Facts.add,names_append,Finset.mem_union] at mem
  apply Or.elim (show n ∈ factNames K ∨ n ∈ reqNames req by
    simp only [factNames,reqNames,Finset.mem_union]; tauto) (fun h => hK h) (fun h => hr h)

theorem request_image (π : Equiv.Perm Nat) (req : Cut.Request D) {n : Nat}
    (mem : n ∈ reqNames (Renaming.request π req)) : π.symm n ∈ reqNames req := by
  have lit (q : Query D) (h : n ∈ queryNames (renameQuery π q)) : π.symm n ∈ queryNames q := by
    exact (Finset.mem_union.mp h).elim (fun h => Finset.mem_union_left _ (obs_image π q.1 h))
      (fun h => Finset.mem_union_right _ (obs_image π q.2 h))
  have formulas (xs : ContextualResidual.Problem D) (h : n ∈ namesIn queryNames (xs.map (renameQuery π))) :
      π.symm n ∈ namesIn queryNames xs := by
    obtain ⟨_,hit,occ⟩ := (member_names ..).mp h
    obtain ⟨q,found,rfl⟩ := List.mem_map.mp hit
    exact (member_names ..).mpr ⟨q,found,lit q occ⟩
  have facts (K : Facts D) (h : n ∈ factNames (renameFacts π K)) : π.symm n ∈ factNames K :=
    (Finset.mem_union.mp h).elim (fun h => Finset.mem_union_left _ (formulas K.equal h))
      (fun h => Finset.mem_union_right _ (formulas K.apart h))
  rcases Finset.mem_union.mp mem with left|right
  · exact Finset.mem_union_left _ ((Finset.mem_union.mp left).elim
      (fun h => Finset.mem_union_left _ (facts req.matching h)) (fun h => Finset.mem_union_right _ (facts req.tells h)))
  · obtain ⟨_,hit,occ⟩ := (member_names ..).mp right
    obtain ⟨g,found,rfl⟩ := List.mem_map.mp hit
    exact Finset.mem_union_right _ ((member_names ..).mpr ⟨g,found,lit g.2 occ⟩)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Activations
