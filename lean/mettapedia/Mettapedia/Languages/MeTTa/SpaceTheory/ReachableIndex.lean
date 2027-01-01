module

public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableCalls

/-!
# An addressed realization of local reads

Each prepared slot contains a posting list or an extensional class
observation. The reader traverses no global list. A dynamic request with
no assigned address declines. It cannot certify absence. Only the slots
on the actual path need an address and correct contents.

For a fixed address layout, equal reads have exactly equal visit count
and local charges. This result excludes setup, address resolution,
payload representation, aggregate invalidation and index maintenance.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.Reachable

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (Program run)

structure Addressing (n : Nat) where
  address : Request → Option (Fin n)
  key : Fin n → Request

namespace Addressing

variable {n : Nat} {A : Type}

def execute (d : Addressing n) : Query A → Program (Fin n) Reply (Option A)
  | .pure a => .pure (some a)
  | .read q k =>
    match d.address q with
    | none => .pure none
    | some i => .read i fun x => execute d (k x)

def snapshot (d : Addressing n) (p : List Atom) : Vector Reply n :=
  Vector.ofFn fun i => Reachable.read p (d.key i)

def available (d : Addressing n) (q : Query A) (p : List Atom) :=
  ∀ r ∈ (run (Reachable.read p) q).reads, ∃ i, d.address r.1 = some i ∧ d.key i = r.1

def correctAt (d : Addressing n) (memory : Vector Reply n) (q : Query A) (p : List Atom) :=
  ∀ r ∈ (run (Reachable.read p) q).reads, ∃ i,
    d.address r.1 = some i ∧ d.key i = r.1 ∧ memory[i.val] = r.2

variable {d : Addressing n} {q : Query A} {p a : List Atom}

theorem available.loaded (ok : d.available q p) : d.correctAt (d.snapshot p) q p := by
  intro r h
  obtain ⟨i,atKey,back⟩ := ok r h
  refine ⟨i,atKey,back,?_⟩
  simpa only [snapshot,Vector.getElem_ofFn,Fin.eta,back] using
    Mettapedia.Machines.ReadOnlyQuery.run_agrees (Reachable.read p) q r h

theorem correctAt.reuse {memory : Vector Reply n} (ok : d.correctAt memory q p)
    (quiet : Unreached p a q) : d.correctAt memory q (p++a) := by
  unfold correctAt
  rw [(trace_iff ..).mpr quiet]
  exact ok

def peek (memory : Vector Reply n) (i : Fin n) : Reply := memory[i.val]

/-- Every read can be decoded, including repeated reads and negative lookups. -/
theorem correctAt.exact {memory : Vector Reply n} (ok : d.correctAt memory q p) :
    let actual := run (peek memory) (d.execute q)
    let source := run (Reachable.read p) q
    actual.answer = some source.answer ∧
    actual.reads.map (fun x => (d.key x.1,x.2)) = source.reads := by
  induction q with
  | pure => exact ⟨rfl,rfl⟩
  | read key k ih =>
    obtain ⟨i,loc,tag,v⟩ := ok (key,Reachable.read p key) List.mem_cons_self
    change d.address key = some i at loc
    change d.key i = key at tag
    change peek memory i = Reachable.read p key at v
    have tail : d.correctAt memory (k (Reachable.read p key)) p :=
      fun r h => ok r (List.mem_cons_of_mem _ h)
    obtain ⟨answer,reads⟩ := ih _ tail
    simp only [execute,loc,run,v,answer,List.map_cons,tag,reads,and_self]

/-- The projections charge one dispatch and one inspection per candidate. -/
def price (d : Addressing n) (memory : Vector Reply n) (q : Query A) :=
  ((run (peek memory) (d.execute q)).reads.map fun r => indexedPrice (d.key r.1) r.2).sum

theorem correctAt.price_eq {memory : Vector Reply n} (ok : d.correctAt memory q p) :
    d.price memory q = charge q p indexedPrice := by
  unfold price charge
  rw [← ok.exact.2,List.map_map]
  rfl

/-- Executing the old image, loading a new image and interpreting the
source all agree on this request. The new image can have arbitrary
different values in the other slots. -/
theorem indexed (ok : d.available q p) (quiet : Unreached p a q) :
    let old := d.snapshot p
    let fresh := d.snapshot (p++a)
    let reader := d.execute q
    (run (peek fresh) reader).answer = some (run (Reachable.read (p++a)) q).answer ∧
    run (peek old) reader = run (peek fresh) reader ∧
    d.price old q = d.price fresh q ∧
    d.price fresh q = charge q p indexedPrice := by
  have move := (trace_iff ..).mpr quiet
  have live : d.available q (p++a) := by unfold available; rw [move]; exact ok
  have old := ok.loaded
  have new := live.loaded
  have atAll : run (peek (d.snapshot p)) (d.execute q) =
      run (peek (d.snapshot (p++a))) (d.execute q) := by
    apply Mettapedia.Machines.ReadOnlyQuery.run_eq_of_agrees
    rintro ⟨i,x⟩ h
    have source : (d.key i,x) ∈ (run (Reachable.read p) q).reads := by
      rw [← move,← new.exact.2]
      exact List.mem_map.mpr ⟨(i,x),h,rfl⟩
    change peek (d.snapshot p) i = x
    have agrees := Mettapedia.Machines.ReadOnlyQuery.run_agrees (Reachable.read p)
      q (d.key i,x) source
    simpa only [peek,snapshot,Vector.getElem_ofFn,Fin.eta] using agrees
  have paid : d.price (d.snapshot p) q = d.price (d.snapshot (p++a)) q := by
    unfold price
    rw [atAll]
  exact ⟨new.exact.1,atAll,paid,paid.symm.trans old.price_eq⟩

end Addressing
end Mettapedia.Languages.MeTTa.SpaceTheory.Reachable
