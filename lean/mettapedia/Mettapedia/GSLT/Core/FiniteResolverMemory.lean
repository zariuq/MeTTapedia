module

public import Mettapedia.GSLT.Core.HistoryResolver
public import Mathlib.Data.Set.Finite.Range

/-! # Finite control memory for typed occurrence paths

At each endpoint, count the distinct future publication languages of its
reachable histories. Exactly when each such set is finite, a deterministic
controller can implement the observation with finite memory at each
endpoint. Publications are predicates; deciding them and constructing the
finite presentation effectively are additional requirements.
-/
@[expose] public section
namespace Mettapedia.GSLT.HistoryResolver

open Quiver
universe u v w
variable {V : Type u} [Quiver.{v} V] {start : V} {O : Type w}

def futureMap (L : Language start O) (s : V) : Path start s → Language s O :=
  fun h => @residual _ _ _ _ L _ h

def Futures (L : Language start O) (s : V) : Set (Language s O) :=
  Set.range (futureMap L s)

private def record (L : Language start O) {s : V} (h : Path start s) : Futures L s :=
  ⟨futureMap L s h, ⟨h,rfl⟩⟩

private def next (L : Language start O) {s t : V} (r : Futures L s) (e : s ⟶ t) : Futures L t :=
  ⟨@advance _ _ _ _ _ r.val e, by
    obtain ⟨h, same⟩ := r.property
    refine ⟨h.cons e, ?_⟩
    rw [← same]
    funext z k o
    simp only [futureMap, advance, residual, ← Path.comp_assoc]
    rfl⟩

private theorem next_record (L : Language start O) {s t : V} (h : Path start s) (e : s ⟶ t) :
    next L (record L h) e = record L (h.cons e) := by
  apply Subtype.ext
  funext z k o
  simp only [next, record, advance, futureMap, residual, ← Path.comp_assoc]
  rfl

private theorem run_records (L : Language start O) {s : V} (h : Path start s) :
    foldMemory (M := fun a => ↥(Futures L a)) (next L) (record L .nil) h = record L h := by
  induction h with
  | nil => rfl
  | cons h e ih => exact (congrArg (fun r => next L r e) ih).trans (next_record L h e)

theorem finite_memory_iff (L : Language start O) :
    (∃ (M : V → Type (max u v w)) (initial : M start)
        (update : ∀ {s t : V}, M s → (s ⟶ t) → M t)
        (output : ∀ {s : V}, M s → O → Prop),
      (∀ s, Finite (M s)) ∧ ∀ {s} (h : Path start s) o, output (foldMemory update initial h) o ↔ L h o) ↔
      ∀ s, (Futures L s).Finite := by
  constructor
  · rintro ⟨M,initial,update,output,finite,correct⟩ s
    let := finite s
    let future : M s → Language s O := fun m {_} k o => output (foldMemory update m k) o
    apply (Set.finite_range future).subset
    rintro r ⟨h,rfl⟩
    refine ⟨foldMemory update initial h, ?_⟩
    funext z k o
    exact propext (by simpa only [future, futureMap, residual, foldMemory_comp] using correct (h.comp k) o)
  · intro finite
    refine ⟨(fun s => ↥(Futures L s)),record L .nil, @next _ _ _ _ L,
      fun r o => r.val (.nil) o, fun s => (finite s).to_subtype, ?_⟩
    intro s h o
    rw [run_records]
    rfl

end Mettapedia.GSLT.HistoryResolver
