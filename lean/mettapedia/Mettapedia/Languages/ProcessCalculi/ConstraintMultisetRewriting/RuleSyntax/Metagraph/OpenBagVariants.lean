module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProtectedTermVariants
public import Mettapedia.Logic.LP.StandardizeApart
public import Mathlib.Data.List.Permutation

/-! # The identity of an open bag of already-instantiated atoms
Roots form a bag, but all their unknowns share one namespace. Equality
allows one simultaneous permutation fixing caller-visible names. It
does not identify open stores with different outstanding knowledge.
Neither occurrence IDs, which this observer forgets, nor the order of
enumeration should be recovered from this equivalence. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenBagVariants
open Mettapedia.Logic.LP UnificationRenaming NameAlignment
variable {σ : LPSignature}

def Transports (F : Finset σ.vars) (xs ys : List (Term σ)) (e : Equiv.Perm σ.vars) :=
  Fixes e F ∧ (xs.map (rename e)).Perm ys

def Same (F : Finset σ.vars) (xs ys : List (Term σ)) := ∃ e, Transports F xs ys e

theorem reflexive (F : Finset σ.vars) (xs : List (Term σ)) : Same F xs xs := by
  refine ⟨Equiv.refl _,fun _ _ => rfl,?_⟩
  have ren : rename (σ := σ) id = id := funext rename_id
  simp [Equiv.coe_refl,ren]

theorem inverse {F : Finset σ.vars} {xs ys : List (Term σ)} {e : Equiv.Perm σ.vars}
    (h : Transports F xs ys e) : Transports F ys xs e.symm := by
  refine ⟨fun v m => e.injective (by simpa using (h.1 v m).symm),?_⟩
  have t := h.2.symm.map (rename e.symm)
  have undo : rename (σ := σ) e.symm ∘ rename e = id := funext (rename_leftInverse e e.symm e.left_inv)
  simpa only [List.map_map,undo,List.map_id] using t

theorem compose {F : Finset σ.vars} {xs ys zs : List (Term σ)} {e g : Equiv.Perm σ.vars}
    (h : Transports F xs ys e) (j : Transports F ys zs g) : Transports F xs zs (e.trans g) := by
  refine ⟨fun v m => by simp [h.1 v m,j.1 v m],?_⟩
  simpa only [List.map_map,Function.comp_def,rename_comp,Equiv.coe_trans] using
    (h.2.map (rename g)).trans j.2

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

/-- Deliberately expensive reference: permute root occurrences and
check a single ordered batch. Equal roots retain their multiplicity. -/
def reference (F : Finset σ.vars) (xs ys : List (Term σ)) :=
  ys.permutations.findSome? (ProtectedTermVariants.align F xs)

theorem reference_sound (F : Finset σ.vars) (xs ys : List (Term σ)) {ms}
    (found : reference F xs ys = some ms) : Transports F xs ys (perm ms) := by
  obtain ⟨zs,order,hit⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨eq,fixed⟩ := ProtectedTermVariants.sound F xs zs hit
  exact ⟨fixed,eq ▸ List.mem_permutations.mp order⟩

theorem reference_exact (F : Finset σ.vars) (xs ys : List (Term σ)) :
    (reference F xs ys).isSome = true ↔ Same F xs ys := by
  constructor
  · intro ok; obtain ⟨ms,hit⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨_,reference_sound F xs ys hit⟩
  · rintro ⟨e,fixed,order⟩
    exact List.findSome?_isSome_iff.mpr ⟨_,List.mem_permutations.mpr order,
      (ProtectedTermVariants.exact_alignment ..).mpr ⟨e,rfl,fixed⟩⟩

def occurrences : Term σ → List σ.vars
  | .var v => [v]
  | .const _ => []
  | .app _ args => (List.finRange _).flatMap (fun j => occurrences (args j))

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem used (t : Term σ) (v : σ.vars) : v ∈ occurrences t ↔ v ∈ t.freeVars := by
  induction t with
  | var | const => simp [occurrences,Term.freeVars]
  | app f args ih => simp [occurrences,Term.freeVars,ih]

def names (F : Finset σ.vars) (xs : List (Term σ)) :=
  ((xs.flatMap occurrences).dedup).filter (fun v => decide (v ∉ F))

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem mem_names (F : Finset σ.vars) (xs : List (Term σ)) (v : σ.vars) :
    v ∈ names F xs ↔ (∃ t ∈ xs, v ∈ t.freeVars) ∧ v ∉ F := by
  simp [names,used]

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem names_nodup (F : Finset σ.vars) (xs : List (Term σ)) : (names F xs).Nodup :=
  (List.nodup_dedup _).filter _

omit [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem fixed_iff (F : Finset σ.vars) {e : Equiv.Perm σ.vars} (h : Fixes e F) (v : σ.vars) :
    e v ∈ F ↔ v ∈ F := by
  refine ⟨fun m => ?_,fun m => (h v m).symm ▸ m⟩
  have eq := e.injective (h (e v) m)
  rwa [eq] at m

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem names_transport {F : Finset σ.vars} {xs ys : List (Term σ)} {e : Equiv.Perm σ.vars}
    (h : Transports F xs ys e) : ((names F xs).map e).Perm (names F ys) := by
  apply (List.perm_ext_iff_of_nodup ((names_nodup F xs).map e.injective) (names_nodup F ys)).mpr
  intro v
  constructor
  · intro m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    obtain ⟨⟨t,member,used_⟩,free⟩ := (mem_names ..).mp hx
    refine (mem_names ..).mpr ⟨⟨rename e t,h.2.mem_iff.mp (List.mem_map_of_mem member),?_⟩,
      fun at_ => free ((fixed_iff F h.1 _).mp at_)⟩
    exact StructuralTestRenaming.mem_freeVars_rename.mpr ⟨x,used_,rfl⟩
  · intro m
    obtain ⟨⟨t,member,used_⟩,free⟩ := (mem_names ..).mp m
    obtain ⟨u,old,rfl⟩ := List.mem_map.mp (h.2.mem_iff.mpr member)
    obtain ⟨x,usedX,rfl⟩ := StructuralTestRenaming.mem_freeVars_rename.mp used_
    exact List.mem_map.mpr ⟨x,(mem_names ..).mpr ⟨⟨u,old,usedX⟩,
      fun bad => free ((fixed_iff F h.1 _).mpr bad)⟩,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenBagVariants
