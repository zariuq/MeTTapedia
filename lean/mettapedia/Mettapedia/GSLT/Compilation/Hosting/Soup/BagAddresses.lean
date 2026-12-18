module

public import Mathlib.Data.Finset.Interval
public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoCompiledReplay

/-!
# Addresses for a flat bag with a remainder

A contraction selects distinct physical positions in order. At each
selection the digit indexes the remaining positions. No digit is used
for the last possible choice. A surrounding parallel context may leave
some of the unselected positions outside the matched subbag.

The result concerns the addresses of fixed active ports, each matching
one member. It does not impose equations on proof terms. The contractum
and premise evidence are separate from the selection.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.BagAddresses

/-- At one remaining position the only possible index is implicit. -/
def pop (pool digits : List ℕ) : Option (ℕ × List ℕ) :=
  if pool.length = 1 then pool[0]?.map (·,digits)
  else match digits with
    | [] => none
    | i :: more => pool[i]?.map (·,more)

/-- Read the choices for this bag. A pattern inside a selected member
can require further choices, so return the unconsumed suffix. -/
def consume : ℕ → List ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, _, digits => some ([],digits)
  | k+1, pool, digits => do
    let (a,rest) ← pop pool digits
    let (tail,suffix) ← consume k (pool.erase a) rest
    return (a :: tail,suffix)

/-- The last selection must exhaust the word. -/
def select (arity : ℕ) (pool digits : List ℕ) : Option (List ℕ) :=
  match consume arity pool digits with
  | some (picked,[]) => some picked
  | _ => none

def digit (pool : List ℕ) (a : ℕ) (more : List ℕ) :=
  if pool.length = 1 then more else pool.idxOf a :: more

def word : List ℕ → List ℕ → List ℕ
  | _, [] => []
  | pool, a :: tail => digit pool a (word (pool.erase a) tail)

theorem pop_iff {pool digits more : List ℕ} {a : ℕ} (nd : pool.Nodup) :
    pop pool digits = some (a,more) ↔ a ∈ pool ∧ digits = digit pool a more := by
  by_cases one : pool.length = 1
  · obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp one
    simp [pop,digit,eq_comm]
  · rw [pop.eq_def, digit, ite_eq_right one, ite_eq_right one]
    cases digits with
    | nil => simp
    | cons i ds =>
      simp only [Option.map_eq_some_iff,Prod.mk.injEq,List.cons.injEq]
      constructor
      · rintro ⟨b,h,rfl,rfl⟩
        obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp h
        exact ⟨List.getElem_mem hi,(nd.idxOf_getElem i hi).symm,rfl⟩
      · rintro ⟨ha,rfl,rfl⟩
        exact ⟨a,List.getElem?_idxOf ha,rfl,rfl⟩

theorem digit_append (pool : List ℕ) (a : ℕ) (xs ys : List ℕ) :
    digit pool a (xs ++ ys) = digit pool a xs ++ ys := by
  unfold digit
  split <;> rfl

theorem consume_iff {pool chosen digits suffix : List ℕ} (nd : pool.Nodup) :
    consume chosen.length pool digits = some (chosen,suffix) ↔
      chosen.Nodup ∧ chosen ⊆ pool ∧ digits = word pool chosen ++ suffix := by
  induction chosen generalizing pool digits with
  | nil => simp [consume,word]
  | cons a xs ih =>
    simp only [List.length_cons, consume, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, word, List.nodup_cons,
      List.cons_subset]
    constructor
    · rintro ⟨⟨x,rest⟩,hp,⟨ys,suff⟩,run,⟨rfl,rfl⟩,rfl⟩
      obtain ⟨ha,rfl⟩ := (pop_iff nd).mp hp
      change consume ys.length (pool.erase x) rest = some (ys,suff) at run
      obtain ⟨noDup,sub,rfl⟩ := (ih (nd.erase _)).mp run
      exact ⟨⟨fun h => nd.not_mem_erase (sub h),noDup⟩,
        ⟨ha,fun {_} h => List.mem_of_mem_erase (sub h)⟩,digit_append ..⟩
    · rintro ⟨⟨apart,unique⟩,⟨ha,sub⟩,rfl⟩
      rw [← digit_append]
      refine ⟨(a,_),(pop_iff nd).mpr ⟨ha,rfl⟩,(xs,suffix),
        (ih (nd.erase _)).mpr ⟨unique,?_,rfl⟩,⟨rfl,rfl⟩,rfl⟩
      change xs ⊆ pool.erase a
      exact fun {b} h => nd.mem_erase_iff.mpr ⟨fun same => apart (same ▸ h),sub h⟩

/-- At fixed arity the outer choices determine exactly where the
next selection begins, even if the last member was forced. -/
theorem prefix_free {pool xs ys u v : List ℕ} (nd : pool.Nodup)
    (left : xs.Nodup) (hs : xs ⊆ pool) (right : ys.Nodup) (ht : ys ⊆ pool)
    (arity : xs.length = ys.length)
    (eq : word pool xs ++ u = word pool ys ++ v) : xs = ys ∧ u = v := by
  have a := (consume_iff (chosen := xs) (suffix := u) nd).mpr ⟨left,hs,rfl⟩
  have b := (consume_iff (chosen := ys) (suffix := v) nd).mpr ⟨right,ht,rfl⟩
  rw [arity,eq,b] at a
  exact Prod.mk.inj (Option.some.inj a.symm)

/-- The selected positions determine which nested patterns to visit.
If their reader accepts exactly a suffix, the combined reader accepts
exactly that suffix after the outer word. -/
theorem continue_iff {α : Type} {pool chosen digits : List ℕ} (nd : pool.Nodup)
    (next : List ℕ → List ℕ → Option α) (result : α) :
    (do
      let (xs,rest) ← consume chosen.length pool digits
      let x ← next xs rest
      return (xs,x)) = some (chosen,result) ↔
      chosen.Nodup ∧ chosen ⊆ pool ∧
        ∃ rest, digits = word pool chosen ++ rest ∧ next chosen rest = some result := by
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨xs,rest⟩,hp,x,hn,rfl,rfl⟩
    obtain ⟨unique,sub,eq⟩ := (consume_iff nd).mp hp
    exact ⟨unique,sub,rest,eq,hn⟩
  · rintro ⟨unique,sub,rest,eq,hn⟩
    exact ⟨(chosen,rest),(consume_iff nd).mpr ⟨unique,sub,eq⟩,result,hn,rfl,rfl⟩

theorem select_iff {pool chosen digits : List ℕ} (nd : pool.Nodup) :
    select chosen.length pool digits = some chosen ↔
      chosen.Nodup ∧ chosen ⊆ pool ∧ digits = word pool chosen := by
  have h := consume_iff (chosen := chosen) (digits := digits) (suffix := []) nd
  rw [List.append_nil] at h
  rw [← h, select]
  cases consume chosen.length pool digits with
  | none => simp
  | some result =>
    obtain ⟨picked,rest⟩ := result
    cases rest <;> simp

structure Address where
  cut : Option (List ℕ)
  digits : List ℕ
  deriving DecidableEq, Repr

abbrev Pool := Finset ℕ

/-- Root steps have no outer address. Explicit cuts are proper and
written once in increasing order. Singleton positions have their own
ports and cannot serve a pattern requiring two active members. -/
def scope (s : Pool) : Option (List ℕ) → Option Pool
  | none => some s
  | some xs =>
    let part := xs.toFinset
    if part ⊂ s ∧ 2 ≤ part.card ∧ part.sort (· ≤ ·) = xs then some part else none

def outer (s part : Pool) :=
  if part = s then none else some (part.sort (· ≤ ·))

def decode (s : Pool) (arity : ℕ) (a : Address) : Option (List ℕ) :=
  (scope s a.cut).bind fun part => select arity (part.sort (· ≤ ·)) a.digits

def encode (s : Pool) (picked : List ℕ) (part : Pool) : Address :=
  ⟨outer s part, word (part.sort (· ≤ ·)) picked⟩

theorem scope_outer {s part : Pool} (sub : part ⊆ s) (large : 2 ≤ part.card) :
    scope s (outer s part) = some part := by
  by_cases same : part = s
  · subst part
    simp [scope,outer]
  · have proper : part ⊂ s := lt_of_le_of_ne sub same
    simp [scope,outer,same,proper,large]

theorem scope_recovers {s part : Pool} {cut : Option (List ℕ)}
    (h : scope s cut = some part) : part ⊆ s ∧ cut = outer s part := by
  cases cut with
  | none =>
    cases h
    exact ⟨Finset.Subset.refl _, by simp [outer]⟩
  | some xs =>
    unfold scope at h
    dsimp only at h
    split at h
    · rename_i ok
      cases h
      rw [outer,ite_eq_right (ne_of_lt ok.1)]
      exact ⟨ok.1.1,congrArg some ok.2.2.symm⟩
    · cases h

variable {s : Pool} {picked : List ℕ}

/-- An address reads precisely its ordered active positions. Its other
information is the location of the frame boundary. -/
theorem decode_iff (many : 2 ≤ picked.length) (a : Address) :
    decode s picked.length a = some picked ↔
      picked.Nodup ∧ ∃ part ∈ Finset.Icc picked.toFinset s, a = encode s picked part := by
  rw [decode,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨p,hp,chosen⟩
    obtain ⟨sub,cut⟩ := scope_recovers hp
    obtain ⟨unique,inside,ds⟩ := (select_iff (Finset.sort_nodup _ _)).mp chosen
    have left : picked.toFinset ⊆ p := fun i m =>
      (Finset.mem_sort _).mp (inside (List.mem_toFinset.mp m))
    refine ⟨unique,p,Finset.mem_Icc.mpr ⟨left,sub⟩,?_⟩
    cases a
    exact congrArg₂ Address.mk cut ds
  · rintro ⟨unique,p,mem,rfl⟩
    obtain ⟨left,right⟩ := Finset.mem_Icc.mp mem
    have large : 2 ≤ p.card := many.trans (by
      rw [← List.toFinset_card_of_nodup unique]
      exact Finset.card_le_card left)
    refine ⟨p,scope_outer right large,(select_iff (Finset.sort_nodup _ _)).mpr ⟨unique,?_,rfl⟩⟩
    exact fun {_} m => (Finset.mem_sort _).mpr (left (List.mem_toFinset.mpr m))

/-- Enumerate exactly the addresses of one physical firing
with at least two active positions. -/
def addresses (s : Pool) (picked : List ℕ) :=
  if 2 ≤ picked.length ∧ picked.Nodup then (Finset.Icc picked.toFinset s).image (encode s picked) else ∅

theorem mem_addresses (many : 2 ≤ picked.length) (a : Address) :
    a ∈ addresses s picked ↔ decode s picked.length a = some picked := by
  rw [decode_iff many]
  by_cases unique : picked.Nodup
  · simp [addresses,many,unique,Finset.mem_image,eq_comm]
  · simp [addresses,unique]

theorem count (many : 2 ≤ picked.length) (unique : picked.Nodup) (live : picked.toFinset ⊆ s) :
    (addresses s picked).card = 2 ^ (s.card - picked.length) := by
  have inv : ∀ p ∈ Finset.Icc picked.toFinset s, scope s (encode s picked p).cut = some p := by
    intro p ok
    obtain ⟨left,right⟩ := Finset.mem_Icc.mp ok
    apply scope_outer right
    rw [← List.toFinset_card_of_nodup unique] at many
    exact many.trans (Finset.card_le_card left)
  rw [addresses,ite_eq_left (And.intro many unique),Finset.card_image_of_injOn,Finset.card_Icc_finset live,
      List.toFinset_card_of_nodup unique]
  intro a ha b hb eq
  have both := congrArg (fun addr => scope s addr.cut) eq
  exact Option.some.inj ((inv a ha).symm.trans (both.trans (inv b hb)))

#print axioms prefix_free
#print axioms continue_iff
#print axioms select_iff
#print axioms decode_iff
#print axioms count

/-- If the declaration fixes the portion handled by the redex,
the physical participants determine the entire address. In particular
one can put the whole remainder into the context, or all of it into
the rule. Neither presentation admits a second framing. -/
theorem fixed_iff (many : 2 ≤ picked.length) (unique : picked.Nodup)
    {p : Pool} (contains : picked.toFinset ⊆ p) (inside : p ⊆ s) (a : Address) :
    (decode s picked.length a = some picked ∧ scope s a.cut = some p) ↔
      a = encode s picked p := by
  have large {u : Pool} (h : picked.toFinset ⊆ u) : 2 ≤ u.card := by
    have le := Finset.card_le_card h
    rw [List.toFinset_card_of_nodup unique] at le
    exact many.trans le
  rw [decode_iff many]
  constructor
  · rintro ⟨⟨_,q,hq,rfl⟩,atCut⟩
    obtain ⟨left,right⟩ := Finset.mem_Icc.mp hq
    have same := Option.some.inj ((scope_outer right (large left)).symm.trans atCut)
    rw [same]
  · rintro rfl
    exact ⟨⟨unique,p,Finset.mem_Icc.mpr ⟨contains,inside⟩,rfl⟩,scope_outer inside (large contains)⟩

#print axioms fixed_iff

/-- The portion inside the subbag left to its remainder, together with
the surrounding context, accounts for every untouched position once. -/
theorem residue {a : Address} (many : 2 ≤ picked.length)
    (accepted : decode s picked.length a = some picked) :
    ∃ part, scope s a.cut = some part ∧ picked.toFinset ⊆ part ∧
      Disjoint (part \ picked.toFinset) (s \ part) ∧
      (part \ picked.toFinset) ∪ (s \ part) = s \ picked.toFinset := by
  obtain ⟨unique,p,hp,rfl⟩ := (decode_iff many a).mp accepted
  obtain ⟨sub,inside⟩ := Finset.mem_Icc.mp hp
  have large := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup unique] at large
  refine ⟨p,scope_outer inside (many.trans large),sub,
    Finset.disjoint_left.mpr (fun _ x y => (Finset.mem_sdiff.mp y).2 (Finset.mem_sdiff.mp x).1),?_⟩
  ext i
  simp only [Finset.mem_union,Finset.mem_sdiff]
  have first : i ∈ picked.toFinset → i ∈ p := fun h => sub h
  have second : i ∈ p → i ∈ s := fun h => inside h
  tauto

end Mettapedia.GSLT.Compilation.Hosting.Soup.BagAddresses

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.RhoCompiledReplay

open BagAddresses
open RhoOccurrenceAlignment

abbrev ports (ij : ℕ × ℕ) := [ij.1,ij.2]

/-- Read the outer cut and the two inner choices before committing the
actual communication. All other occurrences stay with the same state. -/
def commitAt (x : Prepared) (a : Address) : Option Prepared :=
  match decode x.val.state.present 2 a with
  | some [i,j] => accept x (i,j)
  | _ => none

def framed (x : Prepared) : Finset Address :=
  x.val.communications.toFinset.biUnion (fun ij => addresses x.val.state.present (ports ij))

theorem framed_iff (x : Prepared) (a : Address) :
    a ∈ framed x ↔ ∃ y, commitAt x a = some y := by
  rw [framed,Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨i,j⟩,member,code⟩
    have readout : decode x.val.state.present 2 a = some [i,j] :=
      (mem_addresses (picked := ports (i,j)) (by simp [ports]) a).mp code
    rw [commitAt,readout]
    exact accept_total (List.mem_toFinset.mp member)
  · rintro ⟨y,h⟩
    unfold commitAt at h
    split at h
    · rename_i i j selected
      exact ⟨(i,j),List.mem_toFinset.mpr (accept_listed h),
        (mem_addresses (picked := ports (i,j)) (by simp [ports]) a).mpr selected⟩
    · cases h

theorem per_communication (x : Prepared) {ij : ℕ × ℕ} (mem : ij ∈ x.val.communications) :
    (addresses x.val.state.present (ports ij)).card = 2 ^ (x.val.state.present.card - 2) ∧
    ∃ y, accept x ij = some y ∧
      ∀ a ∈ addresses x.val.state.present (ports ij), commitAt x a = some y := by
  obtain ⟨P,rep⟩ := x.property.2
  obtain ⟨r,ready⟩ := (Snapshot.mem rep x.property.1).mp mem
  have diff : ij.1 ≠ ij.2 := ready.distinct
  have live : (ports ij).toFinset ⊆ x.val.state.present := by
    intro i hi
    simp [ports] at hi
    exact hi.elim (fun h => h.symm ▸ ready.receiver_mem) (fun h => h.symm ▸ ready.sender_mem)
  obtain ⟨y,step⟩ := accept_total mem
  refine ⟨count (picked := ports ij) (by simp [ports]) (by simp [ports,diff]) live,y,step,?_⟩
  intro a ha
  have readout : decode x.val.state.present 2 a = some [ij.1,ij.2] :=
    (mem_addresses (picked := ports ij) (by simp [ports]) a).mp ha
  rw [commitAt,readout]
  exact step

theorem framed_count (x : Prepared) :
    (framed x).card = x.val.communications.length * 2 ^ (x.val.state.present.card - 2) := by
  unfold framed
  rw [Finset.card_biUnion]
  · have eq := Finset.sum_congr (rfl : x.val.communications.toFinset = _)
      (fun ij h => (per_communication x (List.mem_toFinset.mp h)).1)
    rw [eq,Finset.sum_const,List.toFinset_card_of_nodup x.val.distinct,smul_eq_mul]
  · intro ij _ uv _ diff
    apply Finset.disjoint_left.mpr
    intro a h k
    have a1 : decode x.val.state.present 2 a = some (ports ij) :=
      (mem_addresses (picked := ports ij) (by simp [ports]) a).mp h
    have a2 : decode x.val.state.present 2 a = some (ports uv) :=
      (mem_addresses (picked := ports uv) (by simp [ports]) a).mp k
    have equal := Option.some.inj (a1.symm.trans a2)
    simp only [ports,List.cons.injEq,and_true] at equal
    exact diff (Prod.ext equal.1 equal.2)

#print axioms BagAddresses.residue
#print axioms framed_iff
#print axioms per_communication
#print axioms framed_count

end Mettapedia.GSLT.Compilation.Hosting.Soup.RhoCompiledReplay
