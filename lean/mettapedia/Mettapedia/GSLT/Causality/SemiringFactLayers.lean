module

public import Mettapedia.GSLT.Causality.SemiringFactProofs

/-! # Which original proof occurrences a semi-naive round adds
Compare the first-new-premise traversal with fresh full unfolding at
every depth. The layer is uniquely determined as a bag of labelled
proofs; uniqueness is *not* by cancellation in the annotation semiring. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Causality.ResourceInteraction.Deltas.Proofs
open Choices (joins delta mass tariff)
variable {R K : Type*} [DecidableEq R]
local notation "W" => Witness K
variable (S : System R) (p : Presentation S) (rules : List S.Entry) (weight : S.Entry → K)

private theorem ports_split (r : R) (ms : List R) (n i : Nat) (w : K) (a b c : List (List W))
    (ok : (a++b).Perm c) :
    (placed r ms n i w a ++ placed r ms n i w b).Perm (placed r ms n i w c) := by
  apply (List.flatMap_append_perm ..).trans
  apply List.Perm.flatMap_left
  intro x _
  by_cases hit : x.1=r
  · simpa only [hit,ite_true,← List.map_append] using (ok.map (Witness.fire i x.2 w))
  · simp [hit]

theorem distribute (a b c : S.Entry → List (List W)) (r : R) (sub : ∀ e ∈ rules, (a e++b e).Perm (c e)) :
    (emitted S p rules weight a r ++ emitted S p rules weight b r).Perm (emitted S p rules weight c r) := by
  apply (List.flatMap_append_perm ..).trans
  apply List.Perm.flatMap_left
  intro ⟨e,i⟩ at_
  exact ports_split r (p.makes e) 0 i (weight e) _ _ _ (sub e (List.fst_mem_of_mem_zipIdx at_))

private theorem stepped (seeds : List (R × K)) (a b : R → List W) (old : ∀ r,(a r).Perm (b r)) (r : R) :
    (step S p rules weight seeds a r).Perm (step S p rules weight seeds b r) := by
  apply List.Perm.append_left
  have transport (e : S.Entry) := Choices.congr_joins a b (p.args e) (fun key _ => old key)
  apply List.Perm.flatMap_left
  intro ⟨e,i⟩ _
  apply List.Perm.flatMap_left
  intro ⟨t,j⟩ _
  by_cases hit : t=r
  · simpa only [hit,ite_true] using (transport e).map (Witness.fire i j (weight e))
  · simp [hit]

structure Layer (R K : Type*) where
  old : R → List (Witness K)
  new_ : R → List (Witness K)

def Layer.all (u : Layer R K) (r : R) := u.old r++u.new_ r
def next (s : Layer R K) : Layer R K :=
  ⟨s.all,emitted S p rules weight (fun e => delta s.old s.new_ (p.args e))⟩
def layers (seeds : List (R × K)) : Nat → Layer R K
  | 0 => ⟨fun _ => [],step S p rules weight seeds (fun _ => [])⟩
  | n+1 => next S p rules weight (layers seeds n)

theorem layer_exact (seeds : List (R × K)) (n : Nat) (r : R) :
    let s := layers S p rules weight seeds n
    (s.old r).Perm (full S p rules weight seeds n r) ∧ (s.all r).Perm (full S p rules weight seeds (n+1) r) := by
  induction n generalizing r with
  | zero => exact ⟨.refl _,.refl _⟩
  | succ n ih =>
    let s := layers S p rules weight seeds n
    refine ⟨(ih r).2,?_⟩
    change (s.all r ++ emitted S p rules weight (fun e => delta s.old s.new_ (p.args e)) r).Perm
      (step S p rules weight seeds (full S p rules weight seeds (n+1)) r)
    have old_step : (s.all r).Perm (step S p rules weight seeds s.old r) :=
      (ih r).2.trans (stepped S p rules weight seeds _ _ (fun o => (ih o).1.symm) r)
    apply (old_step.append_right _).trans
    unfold step; rw [List.append_assoc]
    have split_ := distribute S p rules weight (fun e => joins s.old (p.args e))
      (fun e => delta s.old s.new_ (p.args e)) (fun e => joins s.all (p.args e)) r
      (fun e _ => Choices.partition s.old s.new_ (p.args e))
    apply (split_.append_left _).trans
    exact stepped S p rules weight seeds s.all _ (fun key => (ih key).2) r

theorem new_exact (seeds : List (R × K)) (n : Nat) (r : R) (offer : List W) :
    (full S p rules weight seeds n r++offer).Perm (full S p rules weight seeds (n+1) r) ↔
      offer.Perm ((layers S p rules weight seeds n).new_ r) := by
  obtain ⟨prev,current⟩ := layer_exact S p rules weight seeds n r
  let s := layers S p rules weight seeds n
  have reference : (full S p rules weight seeds n r ++ s.new_ r).Perm (full S p rules weight seeds (n+1) r) :=
    (prev.symm.append_right _).trans current
  exact ⟨fun h => (List.perm_append_left_iff _).mp (h.trans reference.symm),
    fun h => (h.append_left _).trans reference⟩

section Algebra
variable [CommSemiring K]

omit [DecidableEq R] in
private theorem mass_all (s : Layer R K) :
    mass weigh ∘ s.all=(mass weigh ∘ s.old)+(mass weigh ∘ s.new_) := by
  funext r; simp [Layer.all,mass,Function.comp_def]

/-- The arithmetic delta prices the new proof layer itself, even in a
semiring where the two adjacent scalar totals do not determine it. -/
theorem layer_mass (seeds : List (R × K)) (n : Nat) :
    let trees := layers S p rules weight seeds n
    let amounts := after S p.toLayout rules (seedValue seeds) weight n
    mass weigh ∘ trees.old=amounts.before ∧ mass weigh ∘ trees.new_=amounts.fresh := by
  induction n with
  | zero =>
    have zero : (mass (K:=K) weigh ∘ (fun _ : R => ([] : List W)))=0 := by funext; rfl
    refine ⟨rfl,?_⟩; funext r
    change mass weigh (step S p rules weight seeds (fun _ => []) r)=_
    rw [one_mass,zero]; rfl
  | succ n ih =>
    let s := layers S p rules weight seeds n
    let t := after S p.toLayout rules (seedValue seeds) weight n
    obtain ⟨old,new_⟩ := ih
    refine ⟨(mass_all s).trans (congrArg₂ (·+·) old new_),?_⟩
    funext r
    change mass weigh (emitted S p rules weight (fun e => delta s.old s.new_ (p.args e)) r)=
      increment S p.toLayout rules weight t.before t.fresh r
    rw [emitted_mass]; unfold increment
    apply congrArg List.sum; apply List.map_congr_left; intro e _
    rw [Choices.delta_mass]; exact congrArg (fun (v : K) => ((S.produce e.2).count r : K)*(weight e*v))
      (congrArg₂ (fun old fresh => (sweep old fresh (p.args e)).2) old new_)
end Algebra
end Mettapedia.GSLT.Causality.ResourceInteraction.Deltas.Proofs

