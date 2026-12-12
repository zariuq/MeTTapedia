module

public import Mettapedia.GSLT.Control.PairedComparison

/-! # Transport of declaration ranks through a comparison strategy

Two distinct waiting heads are the only place where the comparison
consults their ranks. Its complete next move is invariant exactly when
every such pair keeps its yielding decision. Tables can therefore use
sparse ranks, or compact their ranks where this condition holds. Splitting
a tie can change which subcomputation the machine starts.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.Control.Comparison.Language
variable {T K : Type} [DecidableEq T] [DecidableEq K]

def rerank (L : Language T K) (f : T → Nat → Nat) : Language T K :=
  { L with waiting := fun h => (L.waiting h).map fun (i,t) => (f h i,t) }

def OrderAgreement (L : Language T K) (f : T → Nat → Nat) : Prop :=
  ∀ h g i t j u, h ≠ g → L.waiting h = some (i,t) → L.waiting g = some (j,u) →
    L.yields (f h i) (f g j) = L.yields i j

omit [DecidableEq T] [DecidableEq K] in
private theorem apart_eq {L : Language T K} {f} (ok : L.OrderAgreement f) {h g : T} (ne : h ≠ g)
    (fs gs : List (Frame T K)) : (L.rerank f).apart h fs g gs = L.apart h fs g gs := by
  cases a : L.waiting h with
  | none => cases b : L.waiting g <;> simp [rerank,apart,a,b]
  | some p =>
    obtain ⟨i,t⟩ := p
    cases b : L.waiting g with
    | none => simp [rerank,apart,a,b]
    | some q =>
      obtain ⟨j,u⟩ := q
      simp [rerank,apart,a,b,ok h g i t j u ne a b]

/-- Necessary and sufficient on the whole comparison state space. -/
theorem next_rerank_iff (L : Language T K) (f : T → Nat → Nat) :
    (∀ q, (L.rerank f).next q = L.next q) ↔ L.OrderAgreement f := by
  constructor
  · intro same h g i t j u ne a b
    have observed := same (.ends (.stuck h []) (.stuck g []))
    simp only [next,ne,ite_false,apart,rerank,a,b,Option.map_some] at observed
    cases changed : L.yields (f h i) (f g j) <;> cases original : L.yields i j <;> simp_all
  · intro order q
    cases q with
    | terms | left | right | back => rfl
    | parts xs ys => cases xs <;> cases ys <;> rfl
    | frames xs ys => cases xs <;> cases ys <;> rfl
    | ends v w =>
      cases v with
      | value k ps =>
        cases w with
        | value => rfl
        | stuck h fs =>
          cases d : L.waiting h <;> simp [next,rerank,d]
      | stuck h fs =>
        cases w with
        | value k ps => cases d : L.waiting h <;> simp [next,rerank,d]
        | stuck g gs =>
          by_cases eq : h = g
          · simp [next,eq]
          · simpa only [next,eq,ite_false] using apart_eq order eq fs gs

omit [DecidableEq T] [DecidableEq K] in
private theorem resume_eq (L : Language T K) (f : T → Nat → Nat) (k : Waits T K) (b : Bool) :
    (L.rerank f).resume k b = L.resume k b := by
  cases k with
  | parts | frames => cases b <;> rfl
  | heads h fs gs => cases b <;> cases wait_ : L.waiting h <;> simp [resume,rerank,wait_]

/-- The entire comparison has the same calls and continuations. Hence
every finite machine budget, including a cutoff, gives the same answer. -/
theorem procedure_rerank {L : Language T K} {f} (ok : L.OrderAgreement f) :
    (L.rerank f).comparison = L.comparison := by
  change Procedure.mk _ _ = Procedure.mk _ _
  rw [funext ((next_rerank_iff L f).mpr ok),funext (fun k => funext (resume_eq L f k))]

theorem budget_rerank {L : Language T K} {f} (ok : L.OrderAgreement f) (n : Nat) (a b : T) :
    (L.rerank f).answer n a b = L.answer n a b := by
  unfold answer; rw [procedure_rerank ok]

omit [DecidableEq T] [DecidableEq K] in
@[simp] theorem rerank_id (L : Language T K) : L.rerank (fun _ i => i) = L := by
  cases L with
  | mk move plug view waits yields =>
    simp [rerank]

omit [DecidableEq T] [DecidableEq K] in
theorem rerank_comp (L : Language T K) (f g : T → Nat → Nat) :
    (L.rerank f).rerank g = L.rerank (fun h => g h ∘ f h) := by
  simp [rerank,Option.map_map,Function.comp_def]

theorem OrderAgreement.comp {L : Language T K} {f g} (first : L.OrderAgreement f)
    (second : (L.rerank f).OrderAgreement g) : L.OrderAgreement (fun h => g h ∘ f h) := by
  apply (next_rerank_iff ..).mp
  intro q; rw [←rerank_comp,(next_rerank_iff ..).mpr second q,(next_rerank_iff ..).mpr first q]

end Mettapedia.GSLT.Control.Comparison.Language
