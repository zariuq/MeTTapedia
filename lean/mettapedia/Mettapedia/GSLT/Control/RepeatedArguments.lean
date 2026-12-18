module

public import Mettapedia.GSLT.Control.TemplateFrames
public import Mettapedia.GSLT.Control.OpenIntermediates

/-!
# Reindexing arguments with repetition

An image can use a parameter several times and in arbitrary order.
Each use will receive its own copy of an inner computation. A missing
argument would remove that computation entirely. The distinction
matters for retaining a set occurrence beside its contractum.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.OperatorTemplates

open Mettapedia.OSLF.MeTTaIL Syntax
open ContextSubstitution (substitute substituteList_eq_map)
open CollectionLaws (splice)

namespace Repetition

def index : Pattern → Option Nat
  | .bvar i => some i
  | _ => none

def complete (a : Rule) : Bool :=
  match a.image with
  | .apply _ args =>
    (args.mapM index).any fun js => js.all (· < a.arity) &&
      (List.range a.arity).all (fun i => js.contains i)
  | _ => false

def Admitted (f : Action) := f.all complete = true

variable {f : Action}

theorem layout {a : Rule} (ok : complete a) :
    ∃ (c : String) (js : List Nat), a.image = .apply c (js.map Pattern.bvar) ∧ ∀ j, j ∈ js ↔ j < a.arity := by
  unfold complete at ok
  split at ok
  next c args shape =>
    rw [shape]
    cases seen : args.mapM index with
    | none => rw [seen] at ok; contradiction
    | some js =>
      rw [seen,Option.any_some] at ok
      obtain ⟨inside,all⟩ := Bool.and_eq_true_iff.mp ok
      refine ⟨c,js,?_,?_⟩
      · have inv : ∀ xs ks, List.mapM index xs = some ks → xs = ks.map Pattern.bvar := by
          intro xs ks eq
          have pairs := List.mapM_eq_some_iff_forall₂.mp eq
          clear eq
          induction pairs with
          | nil => rfl
          | @cons x j xs ks read _ ih =>
            cases x <;> cases read
            exact congrArg (_ :: ·) ih
        exact congrArg (Pattern.apply c) (inv _ _ seen)
      · intro j
        exact ⟨fun h => of_decide_eq_true (List.all_eq_true.mp inside j h),fun h =>
          List.contains_iff_mem.mp (List.all_eq_true.mp all _ (List.mem_range.mpr h))⟩
  next => contradiction

theorem reindex (ok : Admitted f) (op : String) (n : Nat) :
    ∃ (c : String) (js : List Nat), (∀ j, j ∈ js ↔ j < n) ∧
      ∀ xs : List Pattern, xs.length = n → build f op xs = .apply c (js.map (slots xs)) := by
  cases eq : lookup f op n with
  | none =>
    refine ⟨op,List.range n,fun _ => List.mem_range,fun xs len => ?_⟩
    rw [build,len,eq]
    apply congrArg (Pattern.apply op)
    apply List.ext_getElem (by simp [len])
    intro j lt _
    simp [slots,List.getElem?_eq_getElem lt]
  | some a =>
    obtain ⟨c,js,shape,members⟩ := layout
      (List.all_eq_true.mp ok a (List.mem_of_find?_eq_some eq))
    rw [size eq] at members
    refine ⟨c,js,members,fun xs len => ?_⟩
    rw [build,len,eq]
    simp only [shape,substitute,substituteList_eq_map,List.map_map]
    rfl

theorem nonempty_image (ok : Admitted f) (op : String) (x : Pattern) (xs : List Pattern) :
    ∃ c a b, term f (.apply op (x :: xs)) = .apply c (a :: b) := by
  obtain ⟨c,js,all,form⟩ := reindex ok op (xs.length+1)
  have used := (all 0).mpr (Nat.zero_lt_succ _)
  rw [term,args,form _ (by simp)]
  cases js with
  | nil => contradiction
  | cons => exact ⟨_,_,_,rfl⟩

theorem splices (ok : Admitted f) {k : CollType} {unit : Option String}
    (good : compatible f k unit) (x : Pattern) :
    (splice ⟨k,unit⟩ x).map (term f) = splice ⟨k,unit⟩ (term f x) :=
  splices_of_nonempty (nonempty_image ok) good x

#print axioms reindex

end Repetition
end Mettapedia.GSLT.Control.OperatorTemplates
