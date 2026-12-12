module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressPublication

/-!
# Changing the coordinates of live occurrences

Relabeling changes occurrence names, not values, child paths, or
edit order. It is an action of a supplied equivalence, not a way
of inferring that two equal values share an origin.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressRelabeling

open Publication
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

variable {O P Q : Type*}

def address (e : O ≃ P) (a : Address O) : Address P := (e a.1,a.2)

def store (e : O ≃ P) (s : Store O) : Store P :=
  ⟨s.live.map e.toEmbedding,s.label ∘ e.symm⟩

def write (e : O ≃ P) : Write O → Write P
  | .erase o => .erase (e o)
  | .insert o v => .insert (e o) v
  | .put a v => .put (address e a) v

@[simp] theorem at_label (e : O ≃ P) (s : Store O) (o : O) :
    (store e s).label (e o) = s.label o := by
  simp [store]

@[simp] theorem at_live (e : O ≃ P) (s : Store O) (o : O) :
    e o ∈ (store e s).live ↔ o ∈ s.live := by
  simp [store]

@[simp] theorem read_relabel [DecidableEq O] [DecidableEq P]
    (e : O ≃ P) (s : Store O) (a : Address O) :
    (store e s).read (address e a) = s.read a := by
  simp [Store.read,address]

@[simp] theorem write_address (e : O ≃ P) (w : Write O) :
    (write e w).address = address e w.address := by
  cases w <;> rfl

@[simp] theorem separated_relabel [DecidableEq O] [DecidableEq P]
    (e : O ≃ P) (a b : Address O) :
    separated (address e a) (address e b) = separated a b := by
  have roots : (e a.1 != e b.1) = (a.1 != b.1) := Bool.eq_iff_iff.mpr (by simp)
  simp [separated,address,roots]

@[simp] theorem store_refl (s : Store O) : store (Equiv.refl O) s = s := by
  cases s
  simp [store]

theorem store_trans (e : O ≃ P) (f : P ≃ Q) (s : Store O) :
    store f (store e s) = store (e.trans f) s := by
  simp [store,Finset.map_map,Function.comp_def]

@[simp] theorem store_inverse (e : O ≃ P) (s : Store O) :
    store e.symm (store e s) = s := by
  rw [store_trans,Equiv.self_trans_symm,store_refl]

private theorem update_label [DecidableEq O] [DecidableEq P]
    (e : O ≃ P) (s : O → Tree) (o : O) (v : Tree) :
    Function.update (s ∘ e.symm) (e o) v = Function.update s o v ∘ e.symm := by
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  by_cases eq : i = o <;> simp [eq]

@[simp] theorem apply_relabel [DecidableEq O] [DecidableEq P]
    (e : O ≃ P) (s : Store O) (w : Write O) :
    apply? (store e s) (write e w) = (apply? s w).map (store e) := by
  cases w with
  | erase o =>
    simp only [write,apply?,at_live]
    split <;> simp [store,Finset.map_erase]
  | insert o v =>
    simp only [write,apply?,at_live]
    split <;> simp [store,Finset.map_insert,update_label]
  | put a v =>
    rcases a with ⟨o,p⟩
    simp only [write,address,apply?,at_live,at_label]
    split
    · simp only [store,Option.map_map,Function.comp_def]
      apply congrArg (fun f : Tree → Store P => (replace? (s.label o) p v).map f)
      funext value
      exact congrArg (Store.mk _) (update_label e s.label o value)
    · rfl

/-- No grant is transported by relabeling alone. The target writer
must agree on these edits for the same batch to run there. -/
theorem stage_relabel [DecidableEq O] [DecidableEq P] (e : O ≃ P)
    (s : Store O) (edits : List (Write O)) (can : Write O → Bool) (later : Write P → Bool)
    (authority : ∀ w ∈ edits, later (write e w) = can w) :
    stage later (store e s) (edits.map (write e)) = (stage can s edits).map (store e) := by
  induction edits generalizing s with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.map_cons,stage,authority w (.head _),apply_relabel]
    split
    · cases apply? s w with
      | none => rfl
      | some t =>
        simp only [Option.map_some,Option.bind_some]
        exact ih t (fun v hv => authority v (.tail _ hv))
    · rfl

theorem batch_relabel [DecidableEq O] [DecidableEq P] (e : O ≃ P)
    {s t : Store O} {can : Write O → Bool} {later : Write P → Bool} {edits : List (Write O)}
    (authority : ∀ w ∈ edits, later (write e w) = can w) :
    Batch later (store e s) (edits.map (write e)) (store e t) ↔ Batch can s edits t := by
  rw [← Publication.batch_exact,stage_relabel e s edits can later authority,
    ← Publication.batch_exact]
  cases h : stage can s edits with
  | none => simp
  | some u =>
    simp only [Option.map_some,Option.some.injEq]
    exact ⟨fun eq => by simpa using congrArg (store e.symm) eq,congrArg (store e)⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressRelabeling
