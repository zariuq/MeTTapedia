module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Equivalence.Renaming

/-! # Presenting a bag by numbered occurrences

Reordering a finite presentation relabels occurrence addresses, including
the witnesses of checks and collections. It fixes the entire unused tail:
a client need not relocate an unrelated fresh address. This statement is
about bags, not sequence-valued constructors or ordered answer streams. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagOccurrences

private def underHead (e : Equiv.Perm Nat) : Equiv.Perm Nat where
  toFun | 0 => 0 | i+1 => e i + 1
  invFun | 0 => 0 | i+1 => e.symm i + 1
  left_inv i := by cases i <;> simp
  right_inv i := by cases i <;> simp

/-- Lookups agree at corresponding addresses, even if labels repeat.
In particular, no equality test on the labels is required. -/
theorem relocation {xs ys : List α} (perm : xs.Perm ys) :
    ∃ e : Equiv.Perm Nat, (∀ i, ys[e i]? = xs[i]?) ∧
      ∀ i, xs.length ≤ i → e i = i := by
  induction perm with
  | nil => exact ⟨Equiv.refl _,fun _ => rfl,fun _ _ => rfl⟩
  | cons a _ ih =>
    obtain ⟨e,reads,unused⟩ := ih
    refine ⟨underHead e,?_,?_⟩
    · intro i; cases i with
      | zero => rfl
      | succ i => exact reads i
    · intro i h; cases i with
      | zero => rfl
      | succ i => exact congrArg Nat.succ (unused i (Nat.le_of_succ_le_succ h))
  | swap a b zs =>
    refine ⟨Equiv.swap 0 1,?_,?_⟩
    · intro i; match i with
      | 0 => simp
      | 1 => simp
      | n+2 => simp [Equiv.swap_apply_def]
    · intro i hi
      simp only [List.length_cons] at hi
      have lo : 2 ≤ i := by omega
      exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  | trans p q hp hq =>
    obtain ⟨e,er,ef⟩ := hp
    obtain ⟨f,fr,ff⟩ := hq
    refine ⟨e.trans f,fun i => (fr (e i)).trans (er i),?_⟩
    intro i hi
    change f (e i) = i
    rw [ef i hi,ff i (p.length_eq ▸ hi)]

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Equivalence
universe u v w z
variable {Obj : Type u} {Tm : Obj → Type v} {Hom : Obj → Obj → Type w}

/-- Entries not in the live range are unobservable; using a common value
there gives literal equality of the total label functions as well. -/
def present {a : Obj} (k : EquationStore (Tm a)) (unused : Tm a) (xs : List (Tm a)) :
    State Tm Nat := ⟨a,k,Finset.range xs.length,fun i => xs[i]?.getD unused⟩

private theorem slots {xs ys : List α} (e : Equiv.Perm Nat) (reads : ∀ i, ys[e i]? = xs[i]?) :
    (Finset.range xs.length).map e.toEmbedding = Finset.range ys.length := by
  ext i
  rw [Finset.mem_map_equiv,Finset.mem_range,Finset.mem_range]
  have at_ := reads (e.symm i)
  rw [e.apply_symm_apply] at at_
  rw [← not_le,← not_le,← List.getElem?_eq_none_iff,← List.getElem?_eq_none_iff,at_]

theorem states {a : Obj} (k : EquationStore (Tm a)) (unused : Tm a)
    {xs ys : List (Tm a)} (p : xs.Perm ys) :
    ∃ e : Equiv.Perm Nat, renameState e (present k unused xs) = present k unused ys ∧
      ∀ i, xs.length ≤ i → e i = i := by
  obtain ⟨e,reads,fixed⟩ := relocation p
  refine ⟨e,?_,fixed⟩
  have lab : (fun i => xs[e.symm i]?.getD unused) = (fun i => ys[i]?.getD unused) := by
    funext i; simpa using congrArg (fun t => Option.getD t unused) (reads (e.symm i)).symm
  simp only [renameState,present,slots e reads,lab]

/-- One relocation works for *all* firings of *all* programs, including
nonmonotone guards, collected occurrence sets and fresh makes. A successful
firing leaves exactly the transported result, including its knowledge. -/
theorem full_firing {a : Obj} (k : EquationStore (Tm a)) (unused : Tm a)
    {xs ys : List (Tm a)} (p : xs.Perm ys) (X : Interface.Frames Tm Hom)
    (E : Extensions.{u,w,z} Hom) :
    ∃ e : Equiv.Perm Nat, (∀ i, xs.length ≤ i → e i = i) ∧
      ∀ (P : Program Tm) (f : Firing Nat E P a),
        ((renameFiring e f).Admits X (present k unused ys) ↔ f.Admits X (present k unused xs)) ∧
        (renameFiring e f).result X (present k unused ys) = renameState e (f.result X (present k unused xs)) := by
  obtain ⟨e,reads,fixed⟩ := relocation p
  refine ⟨e,fixed,?_⟩
  intro P f
  have lab : (fun i => xs[e.symm i]?.getD unused) = (fun i => ys[i]?.getD unused) := by
    funext i; simpa using congrArg (fun t => Option.getD t unused) (reads (e.symm i)).symm
  let law := fun (live : Finset Nat) (label : Nat → Tm a) =>
    let s : State Tm Nat := ⟨a,k,live,label⟩
    ((renameFiring e f).Admits X s ↔ f.Admits X (present k unused xs)) ∧
      (renameFiring e f).result X s = renameState e (f.result X (present k unused xs))
  change law (Finset.range ys.length) _
  rw [← slots e reads,← lab]
  exact And.intro
    (admits_renameFiring X e (s := present k unused xs) f)
    (result_renameFiring X e (s := present k unused xs) f)

private theorem invert_firing {E : Extensions.{u,w,z} Hom} {P : Program Tm} {a : Obj}
    (e : Equiv.Perm Nat) (f : Firing Nat E P a) : renameFiring e.symm (renameFiring e f) = f := by
  have undo (s : Finset Nat) : (s.map e.toEmbedding).map e.symm.toEmbedding = s := by
    ext i; simp [Finset.mem_map_equiv]
  obtain ⟨r,hr,ext_,opening,⟨taken,reads,made⟩,seen⟩ := f
  simp [renameFiring,List.map_map,Function.comp_def,undo]

/-- In both directions on actual witnesses, not merely an agreement of
reachable endpoint sets. In particular two distinct allocations may not
be identified just because the produced values happen to be equal. -/
theorem admissible_bijection {a : Obj} (k : EquationStore (Tm a)) (unused : Tm a)
    {xs ys : List (Tm a)} (p : xs.Perm ys) (X : Interface.Frames Tm Hom) (E : Extensions.{u,w,z} Hom)
    (P : Program Tm) :
    ∃ e : Equiv.Perm Nat, ∃ equiv :
        {f : Firing Nat E P a // f.Admits X (present k unused xs)} ≃
        {g : Firing Nat E P a // g.Admits X (present k unused ys)},
      (∀ i, xs.length ≤ i → e i = i) ∧ ∀ f,
        (equiv f).1 = renameFiring e f.1 ∧
        (equiv f).1.result X (present k unused ys) = renameState e (f.1.result X (present k unused xs)) := by
  obtain ⟨e,fix,valid⟩ := full_firing k unused p X E
  let all : Firing Nat E P a ≃ Firing Nat E P a :=
    ⟨renameFiring e,renameFiring e.symm,invert_firing e,invert_firing e.symm⟩
  exact ⟨e,all.subtypeEquiv (fun f => (valid P f).1.symm),fix,fun f => ⟨rfl,(valid P f.1).2⟩⟩

theorem duplicate_swap :
    let xs := [7,7]
    let e := Equiv.swap 0 1
    e 0 ≠ 0 ∧ e 1 ≠ 1 ∧ ∀ i : Nat, xs[e i]? = xs[i]? := by
  refine ⟨by decide,by decide,?_⟩
  intro i; match i with
  | 0 => decide
  | 1 => decide
  | _+2 => simp [Equiv.swap_apply_def]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagOccurrences
