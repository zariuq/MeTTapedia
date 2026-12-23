module

public import Mettapedia.GSLT.Control.OpeningPatterns

/-!
# Listing the possible literal placements

At each position choose a distinguished literal or the generic name
for that position. Distinctness excludes repeated uses of one literal.
A tuple avoiding the whole finite support requires just one row.
The displayed arity can be arbitrary, including zero.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Control

open Mettapedia.OSLF.MeTTaIL Syntax
open Substitution (freeVars)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (openNames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address Selector Take Cut Segment partOf restOf)

namespace OpeningOrbits

def special (fixed keep : Names) := keep.filter fun x => decide (x ∈ fixed)

def rows (special : Names) : Names → List Names
  | [] => [[]]
  | x :: xs =>
    let tail := rows special xs
    (x::special).flatMap fun y => tail.map (y :: ·)

def fresh (fixed : Names) (n : ℕ) := FrameEnumeration.opening n
  (fixed.toFinset.sup String.length + 1)

def samples (fixed keep : Names) :=
  (rows (special fixed keep) (fresh fixed keep.length)).filter (fun xs => decide xs.Nodup)

variable {fixed keep xs ys : Names}

theorem extra (fixed : Names) (n : ℕ) :
    (fresh fixed n).length = n ∧ (fresh fixed n).Nodup ∧ ∀ z ∈ fresh fixed n, z ∉ fixed := by
  refine ⟨FrameEnumeration.opening_length ..,FrameEnumeration.opening_distinct ..,?_⟩
  intro z mem clash
  have short := Finset.le_sup (f := String.length) (s := fixed.toFinset) (List.mem_toFinset.mpr clash)
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  rw [String.length_replicate] at short
  omega

theorem row_mem {ws sp : Names} (mem : ys ∈ rows sp ws) :
    ys.length = ws.length ∧ ∀ z ∈ ys, z ∈ ws ∨ z ∈ sp := by
  induction ws generalizing ys with
  | nil =>
    simp [rows] at mem
    simp [mem]
  | cons x ws ih =>
    obtain ⟨_,u,v⟩ := List.mem_flatMap.mp mem
    obtain ⟨zs,ok,rfl⟩ := List.mem_map.mp v
    obtain ⟨eq,each⟩ := ih ok
    simp only [List.length_cons,eq,List.forall_mem_cons,true_and]
    exact ⟨(List.mem_cons.mp u).imp_left (fun h => List.mem_cons.mpr (.inl h)),
      fun z m => (each z m).imp_left (List.mem_cons_of_mem _)⟩

theorem tested (yes : xs ∈ samples fixed keep) :
    xs.length = keep.length ∧ xs.Nodup ∧ Good fixed keep xs := by
  obtain ⟨mem,nd⟩ := List.mem_filter.mp yes
  obtain ⟨size,_,away⟩ := extra fixed keep.length
  obtain ⟨eq,each⟩ := row_mem mem
  refine ⟨eq.trans size,of_decide_eq_true nd,?_⟩
  intro z h
  rcases each z h with fresh | chosen
  · exact .inr (away z fresh)
  · exact .inl (List.mem_filter.mp chosen).1

theorem represents (good : Good fixed keep ys) (nd : ys.Nodup) {pool : Names}
    (size : ys.length = pool.length) (unique : pool.Nodup) (clear : ∀ a ∈ pool, a ∉ fixed) :
    ∃ row ∈ rows (special fixed keep) pool, row.Nodup ∧ Same fixed row ys := by
  induction pool generalizing ys with
  | nil =>
    obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero size
    exact ⟨[],List.mem_singleton_self _,List.nodup_nil,.nil⟩
  | cons x rest ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨absent,nodup⟩ := List.nodup_cons.mp nd
      obtain ⟨missed,d⟩ := List.nodup_cons.mp unique
      obtain ⟨zs,present,distinct,same⟩ :=
        ih (fun z m => good z (List.mem_cons_of_mem _ m)) nodup (Nat.succ.inj size) d
          (fun z m => clear z (List.mem_cons_of_mem _ m))
      have make (z : String) (pick : z ∈ x::special fixed keep) (no : z ∉ zs)
          (align : Alike fixed z y) :
          ∃ row ∈ rows (special fixed keep) (x::rest), row.Nodup ∧ Same fixed row (y::ys) :=
        ⟨z::zs,List.mem_flatMap.mpr ⟨_,pick,List.mem_map.mpr ⟨zs,present,rfl⟩⟩,
          List.nodup_cons.mpr ⟨no,distinct⟩,.cons align same⟩
      by_cases lit : y ∈ fixed
      · have kept := (good y List.mem_cons_self).resolve_right (not_not.mpr lit)
        apply make y (List.mem_cons_of_mem x (List.mem_filter.mpr ⟨kept,decide_eq_true lit⟩)) _ (.inl rfl)
        intro m
        obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
        obtain ⟨sameLen,linked⟩ := List.forall₂_iff_get.mp same
        have j : i.val < ys.length := sameLen ▸ i.isLt
        have pair := linked i.val i.isLt j
        have eq := pair.resolve_right (fun h => h.1 lit)
        apply absent
        rw [eq]
        exact List.get_mem ..
      · have free := clear x List.mem_cons_self
        apply make x List.mem_cons_self _ (.inr ⟨free,lit⟩)
        intro m
        exact ((row_mem present).2 _ m).elim missed (fun h => free
          (of_decide_eq_true (List.mem_filter.mp h).2))

end OpeningOrbits

namespace OpeningOrbits

variable {fixed keep : Names} {p : Names → Prop}

theorem finite_test (stable : Stable fixed p) :
    Cofinite keep p ↔ ∀ xs ∈ samples fixed keep, p xs := by
  rw [cofinite_iff stable]
  constructor
  · intro test ys mem
    obtain ⟨len,distinct,good⟩ := tested mem
    exact test ys len distinct good
  intro check ys width nd good
  obtain ⟨n,d,clear⟩ := extra fixed keep.length
  obtain ⟨row,mem,unique,aligned⟩ := represents good nd (width.trans n.symm) d clear
  apply transfer stable aligned unique nd
  exact check row (List.mem_filter.mpr ⟨mem,decide_eq_true unique⟩)

theorem number (lits generic : Names) :
    (rows lits generic).length = (lits.length+1)^generic.length := by
  induction generic with
  | nil => simp [rows]
  | cons x xs ih =>
    have count (options : Names) :
        (options.flatMap fun y => (rows lits xs).map (y::·)).length =
          options.length * (rows lits xs).length := by
      induction options with
      | nil => simp
      | cons y ys k =>
        rw [List.flatMap_cons,List.length_append,List.length_map,k,List.length_cons,Nat.succ_mul,
          Nat.add_comm]
    rw [rows,count,ih,List.length_cons,List.length_cons,pow_succ']

theorem upper (fixed keep : Names) :
    (samples fixed keep).length ≤ ((special fixed keep).length+1)^keep.length := by
  unfold samples
  refine (List.length_filter_le ..).trans ?_
  rw [number,(extra ..).1]

theorem generic (clear : ∀ a ∈ keep, a ∉ fixed) :
    samples fixed keep = [fresh fixed keep.length] := by
  have none : special fixed keep = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr ?_
    intro z m
    obtain ⟨mem,yes⟩ := List.mem_filter.mp m
    exact clear z mem (of_decide_eq_true yes)
  have short (zs : Names) : rows [] zs = [zs] := by
    induction zs with
    | nil => rfl
    | cons x xs ih => simp [rows,ih]
  rw [samples,none,short]
  simp [(extra fixed keep.length).2.1]

end OpeningOrbits

end Mettapedia.GSLT.Control
