module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedJointCertificate

/-! # The additional check for a visitor that observes original emission order
A safe exchange for bags need not preserve a visitor's sequence. Once the
execution certificate supplies the actual receipts and fresh alignment,
comparing just the selected ticket words decides *exactly* whether all
those receipts agree in order. Never use ticket comparison by itself as
evidence of an emission or of the contents of a receipt. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Activations
open Mettapedia.OSLF.Binding
open ScopedOpening (Ext)
open ScopedOpening.Activation (decl)
open ScopedOpening.Export (tag)
open ScopedEncoding (Scope)

/-- A visitor's observation window, not a change to the evaluation strategy. -/
def window {A : Type*} : Option Nat → List A → List A
  | none,xs => xs
  | some n,xs => xs.take n

private theorem eq_of_keys {A K : Type*} (k : A → K) {original u v : List A}
    (unique : (original.map k).Nodup) (left : u ⊆ original) (right : v ⊆ original)
    (same : u.map k = v.map k) : u=v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons x xs ih =>
    cases v with
    | nil => cases same
    | cons y ys =>
      obtain ⟨eq,tail⟩ := List.cons.inj same
      exact congrArg₂ List.cons (List.inj_on_of_nodup_map unique (left (by simp)) (right (by simp)) eq)
        (ih (fun _ h => left (List.mem_cons_of_mem _ h)) (fun _ h => right (List.mem_cons_of_mem _ h)) tail)

private theorem subset_window {A : Type*} (k : Option Nat) (w : List A) : window k w ⊆ w := by
  cases k with | none => exact fun _ h => h | some n => exact (List.take_sublist n w).subset

private theorem window_map {A K : Type*} (k : Option Nat) (f : A → K) (w : List A) :
    (window k w).map f = window k (w.map f) := by cases k <;> simp [window]

theorem filtered_window_iff {A K : Type*} (k : A → K) (keep : A → Bool) (limit : Option Nat) {u v : List A}
    (bag : u.Perm v) (unique : (u.map k).Nodup) :
    window limit (u.filter keep)=window limit (v.filter keep) ↔
      window limit ((u.filter keep).map k)=window limit ((v.filter keep).map k) := by
  rw [← window_map,← window_map]
  exact ⟨congrArg (List.map k),eq_of_keys k unique
    (fun _ h => (List.mem_filter.mp (subset_window _ _ h)).1)
    (fun _ h => bag.mem_iff.mpr (List.mem_filter.mp (subset_window _ _ h)).1)⟩

variable {S : Signature} {L C O I : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
variable {outer : O → Scope (Ext S (decl locals captures))}
local notation "D" => decl locals captures
local notation "State" => Firings.Cursor D outer (I × Nat)
local notation "W" => Firings.Witness D O

def tickets (keep : I → Bool) (w : List (I × Nat)) :=
  (w.filter fun z => keep z.1).map Prod.snd
variable (P : Program locals captures O I)

def orderedOffers (keep : I → Bool) (w : List (Receipt P)) := w.filter (fun r => keep r.1.1.1)

private theorem observed_keys {A : Type*} (g : A → Receipt P) (keep : I → Bool) (w : List A) :
    (orderedOffers P keep (w.map g)).map (fun r => r.1.1.2) = tickets keep (w.map fun x => (g x).1.1) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [orderedOffers,tickets] at ih ⊢
    cases h : keep (g x).1.1.1 <;> simp [h,ih]

variable [DecidableEq S.Srt] [DecidableEq L] [DecidableEq C] [DecidableEq I] [DecidableEq O] [∀ s, DecidableEq (S.Op s)]
variable (pol : Registry P) (cost : I × Nat → Cut.Budget)

private theorem distinct_issued (s : State) (sites : List O) (caller : Finset Nat) (w : List ((I × Nat) × W))
    {b swaps moves} (ok : check P cost pol s sites caller w b swaps=some moves) :
    (w.map (fun x => x.1.2)).Nodup := by
  unfold check at ok; dsimp only at ok
  split at ok
  · cases ok
  · rename_i eligible
    have nd := ((ScopedOpening.Export.Single.permitted_exact P.data_ _ _).mp (by simpa using eligible)).1
    simpa only [List.map_map,Function.comp_def] using nd

/-- Input to the order check is two lists of original firing labels, not
re-evaluated RHS terms. The observer may retain every emission or only
a selected class. Its order may not be deduced from root equality. -/
theorem ordered_iff (s l r : State) (sites : List O) (caller : Finset Nat)
    (all : ∀ o t, s.roots o=some t → o ∈ sites) (targetCost : I × Nat → Cut.Budget)
    {a b swaps moves} (issued : Firings.play (op P) cost s a=(l,.complete))
    (ok : check P cost pol s sites caller (emitted l a.length) b swaps=some moves)
    (replayed : Firings.play (op P) targetCost s b=(r,.complete)) (keep : I → Bool) (limit : Option Nat) :
    let π := NameAlignment.perm moves
    window limit (orderedOffers P keep (((emitted l a.length).map (public_ P)).map (moved P π))) =
      window limit (orderedOffers P keep ((emitted r b.length).map (public_ P))) ↔
      window limit (tickets keep (a.map (tag π))) = window limit (tickets keep b) := by
  let π := NameAlignment.perm moves
  obtain ⟨ws,ids,hist,_⟩ := Firings.completed (op P) cost s l a issued
  have old : emitted l a.length=ws := by simp [emitted,hist,← ids]
  obtain ⟨_,other,_,labels,_,_,perm,done_⟩ := checked P cost pol s l sites caller all targetCost issued ok
  rw [replayed] at done_
  have histR : r.history=other.reverse++s.history := done_.2.2
  have new_ : emitted r b.length=other := by simp [emitted,histR,← labels]
  rw [old] at perm ok ⊢
  rw [new_]
  let g := fun x => moved P π (public_ P x)
  have oldTags : (ws.map fun x => (g x).1.1) = a.map (tag π) := by rw [← ids,List.map_map]; rfl
  have newTags : (other.map fun x => (public_ P x).1.1) = b := labels
  have nd := (distinct_issued P pol cost s sites caller ws ok).map π.injective
  simp only [List.map_map,Function.comp_def] at nd perm ⊢
  have good : (ws.map g).Perm (other.map (public_ P)) := perm
  have unique : ((ws.map g).map fun r => r.1.1.2).Nodup := by
    rw [List.map_map]
    change (ws.map fun x => π x.1.2).Nodup
    exact nd
  exact (filtered_window_iff (fun (r : Receipt P) => r.1.1.2) (fun r => keep r.1.1.1) limit good unique).trans
    (by rw [← oldTags,← newTags,← observed_keys,← observed_keys]; rfl)

private theorem prefix_keys_iff {A K : Type*} (k : A → K) (keep : A → Bool) {u v : List A}
    (unique : (u.map k).Nodup) (seen : v ⊆ u) : (v.filter keep).IsPrefix (u.filter keep) ↔
      ((v.filter keep).map k).IsPrefix ((u.filter keep).map k) := by
  refine ⟨fun h => h.map k,fun h => ?_⟩
  apply List.prefix_iff_eq_take.mpr
  apply eq_of_keys k unique (fun _ m => seen (List.mem_filter.mp m).1)
    (fun _ m => (List.mem_filter.mp ((List.take_sublist _ _).subset m)).1)
  simpa only [List.map_take,List.length_map] using List.prefix_iff_eq_take.mp h

/-- At a budget cut the reached receipts may form a prefix of the original
in order, but that is not a certificate of exhaustion or a guest refusal.
Check just the actual prefix, retaining the undecided label and suffix. -/
theorem stopped_order (s l r : State) (sites : List O) (caller : Finset Nat)
    (all : ∀ o t, s.roots o=some t → o ∈ sites) (targetCost : I × Nat → Cut.Budget)
    {a b swaps moves i why rest} (issued : Firings.play (op P) cost s a=(l,.complete))
    (ok : check P cost pol s sites caller (emitted l a.length) b swaps=some moves)
    (stop : Firings.play (op P) targetCost s b=(r,.stopped i why rest)) (keep : I → Bool) :
    let π := NameAlignment.perm moves
    let n := b.length-(rest.length+1)
    why=.unresolved ∧ b=b.take n++i::rest ∧
      ((orderedOffers P keep ((emitted r n).map (public_ P))).IsPrefix
        (orderedOffers P keep (((emitted l a.length).map (public_ P)).map (moved P π))) ↔
       (tickets keep (b.take n)).IsPrefix (tickets keep (a.map (tag π)))) := by
  let π := NameAlignment.perm moves
  obtain ⟨ws,ids,hist,_⟩ := Firings.completed (op P) cost s l a issued
  have old : emitted l a.length=ws := by simp [emitted,hist,← ids]
  obtain ⟨_,other,_,labels,_,_,perm,done_⟩ := checked P cost pol s l sites caller all targetCost issued ok
  rw [stop] at done_
  obtain ⟨why_,before,e,after_,cut,tail,histR⟩ := done_
  have split_ : b=before.map Prod.fst++i::rest := by rw [← labels,cut,List.map_append,List.map_cons,tail]
  have size : b.length-(rest.length+1)=before.length := by simp [split_]
  have proposed : b.take before.length=before.map Prod.fst := by simp [split_]
  change r.history=before.reverse++s.history at histR
  have seen : emitted r before.length=before := by simp [emitted,histR]
  rw [old] at perm ok ⊢
  dsimp only
  rw [size,proposed,seen]
  refine ⟨why_,split_,?_⟩
  let g := fun x => moved P π (public_ P x)
  have oldTags : (ws.map fun x => (g x).1.1) = a.map (tag π) := by rw [← ids,List.map_map]; rfl
  have nd := (distinct_issued P pol cost s sites caller ws ok).map π.injective
  simp only [List.map_map,Function.comp_def] at nd perm ⊢
  have good : (ws.map g).Perm (other.map (public_ P)) := perm
  have unique : ((ws.map g).map fun t => t.1.1.2).Nodup := by rw [List.map_map]; exact nd
  have partial_ : before.IsPrefix other := ⟨_,cut.symm⟩
  have inside : before.map (public_ P) ⊆ ws.map g :=
    fun _ h => good.mem_iff.mpr ((partial_.map (public_ P)).subset h)
  exact (prefix_keys_iff (fun (t : Receipt P) => t.1.1.2) (fun t => keep t.1.1.1) unique inside).trans
    (by
      have left_ := observed_keys P (public_ P) keep before
      change _=tickets keep (before.map Prod.fst) at left_
      rw [← left_,← oldTags,← observed_keys P g keep ws]
      rfl)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Activations

