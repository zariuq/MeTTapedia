module

public import Mettapedia.GSLT.Compilation.Correctness.BinderDeclarations
public import Mettapedia.OSLF.MeTTaIL.CanonicalRenaming

/-!
# Support for inferred binding declarations

A typed declaration links the source sites to their projections in
occurrence order. A recovery position exists for each inferred
dependency telescope. Any other application may repeat arguments.
When the scope has the same length and its dependency labels are
unambiguous, every occurrence is a permutation of the whole scope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BinderArguments

open Mettapedia.OSLF.MeTTaIL
open Syntax
open TypedOccurrenceReader (Occurrences)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)

variable {xs ys : Scope} {args : List Nat}

/-- A local projection of a full telescope misses no ambient binder. -/
theorem onto (ok : select xs ys = some args) (unique : Unambiguous xs)
    (full : xs.length = ys.length) {j : Nat} (bound : j < ys.length) : j ∈ args := by
  by_contra missing
  obtain ⟨len,within⟩ := bounds ok
  have unused := List.nodup_cons.mpr ⟨missing,distinct ok unique⟩
  have included : j :: args ⊆ List.range ys.length := by
    intro i mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact List.mem_range.mpr bound
    · exact List.mem_range.mpr (within _ m)
  have impossible := unused.length_le_of_subset included
  simp [len,full] at impossible

def resolve (ok : select xs ys = some args) (i : Fin xs.length) : Fin ys.length :=
  let hi := i.isLt.trans_eq (bounds ok).1.symm
  Fin.mk (args[i.val]'hi) ((bounds ok).2 _ (List.getElem_mem hi))

theorem permutation (ok : select xs ys = some args) (unique : Unambiguous xs)
    (full : xs.length = ys.length) : Function.Bijective (resolve ok) := by
  constructor
  · intro i j same
    exact Fin.ext ((distinct ok unique).eq_of_getElem_eq
      (i.isLt.trans_eq (bounds ok).1.symm) (j.isLt.trans_eq (bounds ok).1.symm)
      (congrArg Fin.val same))
  · intro j
    obtain ⟨i,hi,seen⟩ := List.mem_iff_getElem.mp (onto ok unique full j.isLt)
    exact ⟨⟨i,hi.trans_eq (bounds ok).1⟩,Fin.ext seen⟩

/-- Each slot in a computed family refers to the source occurrence at
the same position. Its indices have the declared argument types. -/
structure Supported (dir : Orientation) (places : List Place) (g : Family) : Prop where
  sites : List.Forall₂ (fun p u => u.place = p ∧ g.dependencies.atPlace p = some u.indices)
    (places.filter (·.name == g.name)) g.uses
  recover : recoverable dir g.uses

private theorem read_list {α β : Type} {f : α → Decode β}
    {as : List α} {bs : List β} (ok : as.mapM f = .ok bs) :
    List.Forall₂ (fun x y => f x = .ok y) as bs := by
  induction as generalizing bs with
  | nil => cases ok; exact .nil
  | cons a as ih =>
    rw [List.mapM_cons] at ok
    cases head : f a with
    | error msg => simp [head,bind,Except.bind] at ok
    | ok b =>
      cases tail : as.mapM f with
      | error msg => simp [head,tail,bind,Except.bind] at ok
      | ok rest =>
        simp only [head,tail,bind,Except.bind] at ok
        have same : b :: rest = bs := Except.ok.inj ok
        subst bs
        exact .cons head (ih tail)

variable {r : RewriteRule} {dir : Orientation}

theorem projected {all : List Place} {x : String} {g : Family}
    (ok : project r dir all x = .ok g) :
    g.name = x ∧ Supported dir all g := by
  simp only [project,bind,Except.bind] at ok
  split at ok
  · next home _ =>
    split at ok
    · contradiction
    · rename_i uses read
      split at ok
      · rename_i yes
        cases ok
        refine ⟨rfl,?_,yes⟩
        apply List.Forall₂.imp _ (read_list read)
        intro place u seen
        split at seen
        · rename_i js found
          cases seen
          exact ⟨rfl,found⟩
        · contradiction
      · contradiction
  · contradiction

/-- The inferred part of the declaration has support on the actual
typed occurrences. The explicit part is the original declaration. -/
theorem supported {uses : Occurrences r} {written spec}
    (ok : infer written dir uses = .ok spec) :
    ∃ places groups, spec = augment (explicit written) groups ∧
      List.Forall₂ (fun v p => locate written (TypedOccurrenceReader.captureTable uses.sites) v = .ok p)
        (uses.sites.filter (pending dir written)) places ∧
      List.Forall₂ (fun name g => g.name = name ∧ Supported dir places g)
        (places.map Place.name).eraseDups groups := by
  simp only [infer,bind,Except.bind] at ok
  split at ok
  · contradiction
  · rename_i ps first
    split at ok
    · contradiction
    · rename_i groups second
      split at ok
      · cases ok
        exact ⟨ps,groups,rfl,read_list first,
          List.Forall₂.imp (fun _ _ h => projected h) (read_list second)⟩
      · contradiction


open RuleBinding (ContextualValue instantiateValue? recoverValue? variableSpine?)

private theorem checked_indices (depth : Nat) (js : List Nat)
    (bound : ∀ i ∈ js, i < depth) :
    (js.map Pattern.bvar).mapM (fun t => match t with
      | .bvar i => if i < depth then some i else none
      | _ => none) = some js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.forall_mem_cons] at bound
    rw [List.map_cons,List.mapM_cons,ih bound.2]
    simp [bound.1]

theorem bounded_spine {depth : Nat} (inside : ∀ i ∈ args, i < depth)
    (unique : args.Nodup) : variableSpine? depth (args.map Pattern.bvar) = some args := by
  unfold variableSpine?
  erw [checked_indices _ _ inside]
  simp [unique]

theorem spine (ok : select xs ys = some args) (unique : args.Nodup) :
    variableSpine? ys.length (args.map Pattern.bvar) = some args :=
  bounded_spine (bounds ok).2 unique

/-- At every injective site the actual inverse of occurrence substitution
recovers the original contextual value, including its ambient scope. -/
theorem inverse {ambient : Nat} {body : ContextualValue} {target : Pattern}
    (ok : select xs ys = some args) (unique : args.Nodup)
    (read : instantiateValue? body ambient ys.length (args.map Pattern.bvar) = some target) :
    recoverValue? body.dependencies ambient ys.length (args.map Pattern.bvar) target = some body :=
  CanonicalBags.recoverValue?_instantiateValue? (spine ok unique) read

theorem Supported.recovers {dir : Orientation} {places : List Place} {g : Family}
    (visible : Supported dir places g) :
    ∃ u ∈ g.uses, ∀ {ambient : Nat} {value : ContextualValue} {target : Pattern},
      instantiateValue? value ambient u.place.labels.length u.occurrence.arguments = some target →
      recoverValue? value.dependencies ambient u.place.labels.length u.occurrence.arguments target =
        some value := by
  obtain ⟨u,mem,unique⟩ := recovered visible.recover
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
  have indexed := List.forall₂_iff_get.mp visible.sites
  obtain ⟨same,found⟩ := indexed.2 i.val (i.isLt.trans_eq indexed.1.symm) i.isLt
  rw [← same] at found
  have inside := (Labelled.within (Labelled.interpreted found).1).2
  exact ⟨_,List.get_mem _ i,fun read =>
    CanonicalBags.recoverValue?_instantiateValue? (bounded_spine inside unique) read⟩

end Mettapedia.GSLT.Compilation.Correctness.BinderArguments

#print axioms Mettapedia.GSLT.Compilation.Correctness.BinderArguments.permutation
#print axioms Mettapedia.GSLT.Compilation.Correctness.BinderArguments.supported

#print axioms Mettapedia.GSLT.Compilation.Correctness.BinderArguments.Supported.recovers
