module

public import Mettapedia.Logic.TierZero.QDag.Layout
public import Mettapedia.Logic.TierZero.LeastProofSlice

/-!
# Last-use allocation for any chronological proof graph

A physical bank contains exactly the earlier occurrences still needed by
a future operand or a designated root, once each, in the designated sort.
At entry to the next record, the pending list begins with that record's
premises. Looking at the tail distinguishes a shared read from a last read
even when the two occurrences belong to the same instruction.

This is an existence result about placements. A writer can maintain counts
instead of searching suffixes. Every result is still checked, even if its
destination is discard.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QDag.Layout
open DerivationGraph

variable {S J W O : Type} {n : Nat}

def atSlot (m : Store S (Fin n)) (p : S × Nat) : Option (Fin n) :=
  Bank.lookup (m.bank p.1) p.2

structure Frontier (kind : Nat → S) (m : Store S (Fin n)) (pending : List Nat) : Prop where
  live : ∀ x : Fin n, x.val ∈ pending ↔ ∃ p, atSlot m p = some x
  unique : ∀ {p q x}, atSlot m p = some x → atSlot m q = some x → p = q
  sorted : ∀ {p x}, atSlot m p = some x → p.1 = kind x.val
  stackEmpty : ∀ s, m.stack s = []

variable {kind : Nat → S} {m : Store S (Fin n)} {pending : List Nat}

theorem Frontier.start (kind : Nat → S) (future : List Nat) :
    Frontier kind (Store.empty : Store S (Fin 0)) future where
  live x := Fin.elim0 x
  unique := by intros; contradiction
  sorted := by intros; contradiction
  stackEmpty _ := rfl

variable [DecidableEq S]

def clearAt (m : Store S (Fin n)) (p : S × Nat) : Store S (Fin n) :=
  m.setBank p.1 (Bank.release (m.bank p.1) p.2)

theorem clear_eq (m : Store S (Fin n)) (p q : S × Nat) :
    atSlot (clearAt m p) q = if q = p then none else atSlot m q := by
  obtain ⟨s,i⟩ := p
  obtain ⟨t,j⟩ := q
  by_cases same : t = s
  · subst t
    by_cases h : i = j
    · subst j; simp [atSlot, clearAt, Store.setBank, Bank.released]
    · simp [atSlot, clearAt, Store.setBank, Bank.release_other _ h, Ne.symm h]
  · simp [atSlot, clearAt, Store.setBank, same]

theorem Frontier.take {i} (h : Frontier kind m (i :: pending))
    {x : Fin n} {p} (atP : atSlot m p = some x) (occ : x.val = i) (last : i ∉ pending) :
    Frontier kind (clearAt m p) pending := by
  subst i
  have prior {q y} (now : atSlot (clearAt m p) q = some y) :
      q ≠ p ∧ atSlot m q = some y := by
    rw [clear_eq] at now
    split at now
    · contradiction
    · exact ⟨by assumption,now⟩
  refine ⟨?_,fun a b => h.unique (prior a).2 (prior b).2,fun a => h.sorted (prior a).2,h.stackEmpty⟩
  intro y
  constructor
  · intro mem
    obtain ⟨q,hq⟩ := (h.live y).mp (List.mem_cons_of_mem _ mem)
    have ne : q ≠ p := by
      rintro rfl
      have eq := Option.some.inj (atP.symm.trans hq)
      exact last (eq.symm ▸ mem)
    exact ⟨q,by rw [clear_eq, ite_eq_right ne, hq]⟩
  · rintro ⟨q,hq⟩
    obtain ⟨ne,old⟩ := prior hq
    rcases List.mem_cons.mp ((h.live y).mpr ⟨q,old⟩) with eq | mem
    · have : y = x := Fin.ext eq
      subst y
      exact False.elim (ne (h.unique old atP))
    · exact mem

theorem Frontier.fetch (xs : List Nat) (h : Frontier kind m (xs ++ pending))
    (earlier : ∀ i ∈ xs, i < n) :
    ∃ (ps : List (Port S)) (ys : List (Fin n)) (u : Store S (Fin n)),
      m.fetch ps = some (ys,u) ∧ ys.map Fin.val = xs ∧
      Frontier kind u pending := by
  induction xs generalizing m with
  | nil => exact ⟨[],[],m,rfl,rfl,h⟩
  | cons i xs ih =>
    let x : Fin n := ⟨i,earlier i (by simp)⟩
    obtain ⟨p,hp⟩ := (h.live x).mp (List.mem_cons_self ..)
    have access : ∃ (act : Access) (u : Store S (Fin n)), m.read (kind i,act) = some (x,u) ∧
        Frontier kind u (xs ++ pending) := by
      obtain ⟨s,k⟩ := p
      have eq : s = kind i := h.sorted hp
      subst s
      change Bank.lookup (m.bank (kind i)) k = some x at hp
      by_cases later : i ∈ xs ++ pending
      · have same : i :: (xs ++ pending) = (i :: xs) ++ pending := rfl
        refine ⟨.keep k,m,by simp [Store.read,hp],?_,h.unique,h.sorted,h.stackEmpty⟩
        intro y
        rw [← h.live, ← same, List.mem_cons]
        exact ⟨Or.inr, fun z => z.elim (fun e => e.symm ▸ later) id⟩
      · refine ⟨.take k,clearAt m (kind i,k),by simp [Store.read, clearAt, hp],?_⟩
        exact h.take (p := (kind i,k)) hp rfl later
    obtain ⟨act,u,read,valid⟩ := access
    obtain ⟨ps,ys,v,rest,indices,after⟩ := ih valid
      (fun j hj => earlier j (List.mem_cons_of_mem _ hj))
    exact ⟨(kind i,act) :: ps, x :: ys,v,by simp [Store.fetch, read, rest],
      by simp [indices,x], after⟩

def destination (kind : Nat → S) (n : Nat) (pending : List Nat) : Target S :=
  (kind n, if n ∈ pending then .save else .discard)

def address (m : Store S (Fin n)) (s : S) : S × Nat :=
  (s, Bank.firstFree (m.bank s))

theorem next_slot (kind : Nat → S) (m : Store S (Fin n)) (pending : List Nat)
    (p : S × Nat) :
    atSlot (next m (destination kind n pending)) p =
      if n ∈ pending ∧ p = address m (kind n) then some (Fin.last n)
      else (atSlot m p).map Fin.castSucc := by
  obtain ⟨s,i⟩ := p
  by_cases used : n ∈ pending
  · by_cases same : s = kind n
    · subst s
      by_cases free : i = Bank.firstFree (m.bank (kind n))
      · subst i
        simpa [atSlot,next,destination,used,Store.write,Store.setBank,address,
          Store.map] using Bank.saved (Bank.map Fin.castSucc (m.bank (kind n))) (Fin.last n)
      · have diff : Bank.firstFree (Bank.map Fin.castSucc (m.bank (kind n))) ≠ i := by
          simpa using Ne.symm free
        simp [atSlot,next,destination,used,Store.write,Store.setBank,address,
          Store.map,free,Bank.untouched _ _ i diff,Bank.lookup_map]
    · simp [atSlot,next,destination,used,Store.write,Store.setBank,address,
        Store.map,same,Bank.lookup_map]
  · simp [atSlot,next,destination,used,Store.write,Store.map,Bank.lookup_map]

theorem old_slot (kind : Nat → S) (m : Store S (Fin n)) (pending : List Nat)
    (p : S × Nat) (x : Fin n) :
    atSlot (next m (destination kind n pending)) p = some x.castSucc ↔
      atSlot m p = some x := by
  rw [next_slot]
  split
  · rename_i h
    rw [h.2]
    simp [address,atSlot,Bank.vacant,Ne.symm (Fin.castSucc_ne_last x)]
  · cases atSlot m p <;> simp

theorem new_slot (kind : Nat → S) (m : Store S (Fin n)) (pending : List Nat)
    (p : S × Nat) :
    atSlot (next m (destination kind n pending)) p = some (Fin.last n) ↔
      n ∈ pending ∧ p = address m (kind n) := by
  rw [next_slot]
  split
  · simp_all
  · cases atSlot m p <;> simp_all [Fin.castSucc_ne_last]

theorem Frontier.put (h : Frontier kind m pending) :
    Frontier kind (next m (destination kind n pending)) pending where
  live x := by
    refine Fin.lastCases ?_ (fun y => ?_) x
    · simp [new_slot]
    · simp only [old_slot, Fin.val_castSucc, h.live]
  unique {p q x} := by
    refine Fin.lastCases ?_ (fun y => ?_) x
    · intro a b
      exact (new_slot .. |>.mp a).2.trans (new_slot .. |>.mp b).2.symm
    · simp only [old_slot]
      exact h.unique
  sorted {p x} := by
    refine Fin.lastCases ?_ (fun y => ?_) x
    · intro a
      rw [(new_slot .. |>.mp a).2]
      rfl
    · intro a
      exact h.sorted ((old_slot ..).mp a)
  stackEmpty s := by
    by_cases keep : n ∈ pending <;>
      simp [next, destination, keep, Store.write, Store.setBank, Store.map, h.stackEmpty]

/-- Every future premise and every delivered root is a use. -/
def demand (ns : List (Node J W O)) (roots : List Nat) : List Nat :=
  ns.flatMap Node.parents ++ roots

theorem place (ns : List (Node J W O)) (roots : List Nat)
    (earlier : CheckedProofSlice.Earlier n ns)
    (h : Frontier kind m (demand ns roots)) :
    ∃ (rows : List (Row S J W)) (z : Store S (Fin (n + ns.length))),
      Routes m ns rows z ∧ Frontier kind z roots := by
  induction ns generalizing n with
  | nil => exact ⟨[],m,.nil m,h⟩
  | cons node ns ih =>
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
    have front : Frontier kind m (node.parents ++ demand ns roots) := by
      simpa [demand,List.append_assoc] using h
    obtain ⟨ps,ys,u,found,keys,h'⟩ := Frontier.fetch _ front earlier.1
    obtain ⟨rows,z,rest,final⟩ := ih earlier.2 h'.put
    refine ⟨⟨ps,destination kind n (demand ns roots),node.witness,node.conclusion⟩ :: rows,
      z,?_,final⟩
    cases node
    simp only at keys
    subst_vars
    exact .cons found rest

variable {rules : List J → J → Prop}
    (w : RuleWitness.{0,0} rules)

/-- A routable graph with a designated live output. The symbolic routing
checks concern occurrences only. No proof values occur in the bank. -/
structure Placement (kind : Nat → S) (nodes : List (Node J w.W O)) (root : Nat) where
  rows : List (Row S J w.W)
  bank : Store S (Fin nodes.length)
  route : Routes (Store.empty : Store S (Fin 0)) nodes rows bank
  final : Frontier kind bank [root]
  index : Fin nodes.length
  root_eq : index.val = root
  slot : Nat
  found : atSlot bank (kind root,slot) = some index

theorem placement (kind : Nat → S) (nodes : List (Node J w.W O)) (root : Nat)
    (earlier : CheckedProofSlice.Earlier 0 nodes) (inside : root < nodes.length) :
    Nonempty (Placement w kind nodes root) := by
  have h : ∃ (rows : List (Row S J w.W)) (z : Store S (Fin nodes.length)),
      Routes (Store.empty : Store S (Fin 0)) nodes rows z ∧ Frontier kind z [root] := by
    have result := place nodes [root] earlier (Frontier.start kind _)
    rw [Nat.zero_add] at result
    exact result
  obtain ⟨rows,z,route,final⟩ := h
  let i : Fin nodes.length := ⟨root,inside⟩
  obtain ⟨⟨s,r⟩,atRoot⟩ := (final.live i).mp (List.mem_singleton.mpr rfl)
  have sort : s = kind root := final.sorted atRoot
  subst s
  exact ⟨⟨rows,z,route,final,i,rfl,r,atRoot⟩⟩

/-- Transferring a root by a consuming citation returns the theorem
stored at that exact occurrence in the reference array. -/
theorem Placement.agrees {kind : Nat → S} {nodes : List (Node J w.W O)} {root : Nat}
    (p : Placement w kind nodes root) (claim : J) :
    (∃ m u, run w Store.empty p.rows = some m ∧
        m.read (kind root,.take p.slot) = some (claim,u)) ↔
      ∃ cache, replay w nodes = some cache ∧ cache[root]? = some claim := by
  have hit : p.bank.read (kind root,.take p.slot) =
      some (p.index, clearAt p.bank (kind root,p.slot)) := by
    have old := p.found
    simp only [atSlot] at old
    simp [Store.read, clearAt, old]
  simpa only [p.root_eq] using root_iff w p.route hit claim

/-- The selected root is the last live reference. Taking it empties the
logical frontier even if the implementation keeps its allocated capacity. -/
theorem Placement.drained {kind : Nat → S} {nodes : List (Node J w.W O)} {root : Nat}
    (p : Placement w kind nodes root) :
    ∀ q, atSlot (clearAt p.bank (kind root,p.slot)) q = none := by
  have h := p.final.take p.found p.root_eq (by simp)
  intro q
  cases e : atSlot (clearAt p.bank (kind root,p.slot)) q with
  | none => rfl
  | some x =>
    have bad : x.val ∈ ([] : List Nat) := (h.live x).mpr ⟨_,e⟩
    contradiction

/-- Slicing and last-use allocation compose. The source must first replay
successfully, including checks whose results are ultimately unused. The
least dependency-closed slice is then relocated and only its root is kept.
The existential layout is obtained from chronology, with no assumption that
the desired stack/bank allocation already exists. -/
theorem slice_and_place (kind : Nat → S) (src : List (Node J w.W O)) (root : Nat) (claim : J) :
    (∃ cache, replay w src = some cache ∧ cache[root]? = some claim) ↔
    ∃ (dst : List (Node J w.W O)) (k : Nat) (p : Placement w kind dst k),
      CheckedProofSlice.exportRoot w src root = some (dst,k) ∧
      ∃ m u, run w Store.empty p.rows = some m ∧ m.read (kind k,.take p.slot) = some (claim,u) := by
  constructor
  · rintro ⟨cache,ok,atRoot⟩
    obtain ⟨⟨dst,k⟩,hs⟩ := Option.isSome_iff_exists.mp
      ((CheckedProofSlice.export_iff w src root).mpr ⟨cache,claim,ok,atRoot⟩)
    obtain ⟨big,small,j,left,right,first,last⟩ :=
      CheckedProofSlice.checked w _ _ _ dst k hs
    have ce : cache = big := Option.some.inj (ok.symm.trans left)
    subst big
    have eq : claim = j := Option.some.inj (atRoot.symm.trans first)
    subst j
    have len : small.size = dst.length := by simpa using replayFrom_size w right
    have inside : k < dst.length := len ▸ (Array.getElem?_eq_some_iff.mp last).1
    obtain ⟨p⟩ := placement w kind dst k (CheckedProofSlice.earlier_replay w _ _ _ right) inside
    exact ⟨dst,k,p,hs,(p.agrees w claim).mpr ⟨small,right,last⟩⟩
  · rintro ⟨dst,k,p,hs,done⟩
    obtain ⟨cache,ok,atRoot⟩ := (p.agrees w claim).mp done
    obtain ⟨big,small,j,left,right,first,last⟩ :=
      CheckedProofSlice.checked w _ _ _ dst k hs
    have ce : cache = small := Option.some.inj (ok.symm.trans right)
    subst small
    have eq : claim = j := Option.some.inj (atRoot.symm.trans last)
    exact ⟨big,left,eq.symm ▸ first⟩

end Mettapedia.Logic.TierZero.QDag.Layout
