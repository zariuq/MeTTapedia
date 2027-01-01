module

public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableReplacement

/-!
# Reads latent in a value that may later be executed

A quotation alone performs no read. A consumer that executes a returned
computation must include its possible reads, even when it receives that
value through a formal operand or a helper. This is the latent effect of
a function in the sense of Lucassen and Gifford, *Polymorphic Effect
Systems* (1988), here instantiated on the query algebra of live spaces.

A reply invariant can narrow the possible returned code. Each store
using this narrowing must establish the invariant. An unrestricted
source of executable names can require every target of the dynamic call.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.Reachable.Latent

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (run bind run_bind)

abbrev Mask := Request → Reply → Prop
abbrev Region := Request → Prop

variable {A B : Type} {p : List Atom} {valid : Mask} {region more : Region}
  {out : A → Prop} {finished : B → Prop} {q : Query A}

/-- A read must be accounted for even if the answer is empty. The next
computation can depend on the exact reply. -/
inductive Covers (valid : Mask) (region : Region) (out : A → Prop) : Query A → Prop where
  | pure {x} : out x → Covers valid region out (.pure x)
  | read {key k} : region key → (∀ v, valid key v → Covers valid region out (k v)) →
      Covers valid region out (.read key k)

/-- A store satisfies every assumed reply restriction in the allowed region. -/
def Models (p : List Atom) (valid : Mask) (region : Region) :=
  ∀ key, region key → valid key (Reachable.read p key)

theorem Covers.sound (cover : Covers valid region out q) (safe : Models p valid region) :
    out (run (Reachable.read p) q).answer ∧
      ∀ pair ∈ (run (Reachable.read p) q).reads, region pair.1 := by
  induction cover with
  | pure h => exact ⟨h, by simp [run]⟩
  | read member _ ih =>
    obtain ⟨result, reads⟩ := ih _ (safe _ member)
    exact ⟨result, fun pair mem => by
      rcases List.mem_cons.mp mem with rfl | tail
      · exact member
      · exact reads _ tail⟩

theorem Covers.weaken (cover : Covers valid region out q)
    (includeKey : ∀ key, region key → more key) : Covers valid more out q := by
  induction cover with
  | pure h => exact .pure h
  | read member _ ih => exact .read (includeKey _ member) ih

theorem Covers.sequence {k : A → Query B} (cover : Covers valid region out q)
    (later : ∀ x, out x → Covers valid more finished (k x)) :
    Covers valid (fun key => region key ∨ more key) finished (bind q k) := by
  induction cover with
  | pure h => exact (later _ h).weaken (fun _ => Or.inr)
  | read member _ ih => exact .read (.inl member) ih

/-- The extra reads are paid only when a computation is forced. -/
def force (producer : Query (Query A)) : Query A := bind producer id

theorem quoted (cover : Covers valid more out q) :
    Covers valid (fun _ => False) (Covers valid more out) (.pure q) := .pure cover

theorem execute {producer : Query (Query A)}
    (cover : Covers valid region (Covers valid more out) producer) :
    Covers valid (fun key => region key ∨ more key) out (force producer) :=
  cover.sequence (fun _ body => body)

/-- A generic exclusion usable for weights, aliases, data and declarations. -/
theorem excludes (cover : Covers valid region out q) (safe : Models p valid region)
    (target : Region) (no : ∀ key, region key → ¬target key) :
    ∀ pair ∈ (run (Reachable.read p) q).reads, ¬target pair.1 :=
  fun pair mem => no _ ((cover.sound safe).2 pair mem)

theorem Covers.stable (cover : Covers valid region out q) (safe : Models p valid region)
    (added : List Atom) (untouched : ∀ key, region key → Outside p added key) :
    Unreached p added q :=
  fun pair mem => untouched _ ((cover.sound safe).2 pair mem)

/-- A sharp dynamic condition. Both phases are observed on the old
snapshot. A query that obtains a closure and discards it reads only
the first part. -/
theorem force_iff (producer : Query (Query A)) (p added : List Atom) :
    Unreached p added (force producer) ↔
      Unreached p added producer ∧
      Unreached p added (run (Reachable.read p) producer).answer := by
  simp only [force, Unreached, run_bind, id_eq, List.forall_mem_append]

theorem force_charge (producer : Query (Query A)) (p : List Atom)
    (price : Request → Reply → ℕ) :
    charge (force producer) p price =
      charge producer p price + charge (run (Reachable.read p) producer).answer p price := by
  simp [force, charge, run_bind]

/-- Every residual must still have a valid cover. A choice of allowed
regions may depend on the control state, including its lexical context. -/
theorem update {T S E : Type} (d : Evaluator T S A E) (t : T)
    (allowed : S → Region) (mask : S → Mask) (results : S → Stage S A E → Prop)
    (added : List Atom)
    (localProof : ∀ s, d.Reached p t (.more s) →
      Covers (mask s) (allowed s) (results s) (d.step s) ∧ Models p (mask s) (allowed s))
    (protect : ∀ s, d.Reached p t (.more s) → ∀ key, allowed s key → Outside p added key) :
    d.Avoids p added t := by
  rintro key ⟨s, live, reply, seen⟩
  obtain ⟨cover, safe⟩ := localProof s live
  exact cover.stable safe added (protect s live) (key,reply) seen

end Mettapedia.Languages.MeTTa.SpaceTheory.Reachable.Latent
