module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementSelections

/-!
# Structured replies under an argument permutation

Every selected match of a linear reply has a corresponding match
of its image, with the exact returned labels. This includes binders,
explicit substitutions, nondeterministic collection selection, and
a remainder. A reply can share variables with the caller. Linearity
concerns repetitions inside the reply pattern itself.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Replies

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open LanguageDef.ModuleSource
open Control.OperatorTemplates (term args)

variable {u v : OccurrenceReading} {old new : GrammarRule} (r : Image old new)
  (named : namedArguments? old new) (reads : Commutes r.action u v)

include named reads in

theorem transport (p : Pattern) (d : Nat) : Sends r.action u v d p := by
  induction p using Pattern.inductionOn generalizing d with
  | hfvar x =>
    intro _ a t bs hit
    exact single reads (p := t) (x := x) (a := a) (d := d) hit
  | hbvar i =>
    intro _ a t bs hit
    cases t <;> simp only [matchesAt,matchPatternReading] at hit <;> try contradiction
    split at hit
    · rename_i h
      obtain rfl := List.mem_singleton.mp hit
      refine ⟨.refl _,fun _ => ⟨[],?_,.refl _⟩⟩
      simp only [term,matchesAt,matchPatternReading,h,ite_true,List.mem_singleton]
    · contradiction
  | hlambda name p ih =>
    intro linear a t bs hit
    cases t <;> simp only [matchesAt,matchPatternReading] at hit <;> try contradiction
    obtain ⟨keys,out⟩ := ih (d+1) linear hit
    exact ⟨keys,fun dest => out (dest ++ [0])⟩
  | hmultiLambda n ns p ih =>
    intro linear a t bs hit
    cases t <;> simp only [matchesAt,matchPatternReading] at hit <;> try contradiction
    split at hit
    · rename_i h
      obtain ⟨keys,out⟩ := ih (d+n) linear hit
      refine ⟨keys,fun dest => ?_⟩
      simp only [term,matchesAt,matchPatternReading,h,ite_true]
      exact out (dest ++ [0])
    · contradiction
  | happly op ps ih =>
    intro linear a t bs hit
    cases t <;> simp only [matchesAt,matchPatternReading] at hit <;> try contradiction
    rename_i op' xs
    split at hit
    · rename_i agree
      obtain ⟨opEq,size⟩ := Bool.and_eq_true_iff.mp agree
      obtain rfl := beq_iff_eq.mp opEq
      have len := beq_iff_eq.mp size
      obtain ⟨keys,out⟩ := fields r.action (u := u) (v := v) (ps := ps) (xs := xs) (i := 0)
        (a := a) (d := d) (fun x mem => ih x mem d) linear hit _ (positions named op ps.length)
      refine ⟨keys,fun dest => ?_⟩
      rw [r.acts named,r.acts named,← len,matchesAt,matchPatternReading]
      have lp : (reorder (indices old new op ps.length) (ps.map (term r.action))).Perm
          (ps.map (term r.action)) := reorder.perm (by rw [List.length_map];exact positions named _ _)
      have lx : (reorder (indices old new op ps.length) (xs.map (term r.action))).Perm
          (xs.map (term r.action)) := reorder.perm (by rw [List.length_map,← len];exact positions named _ _)
      rw [ite_eq_left (by rw [lp.length_eq,lx.length_eq]; simp [len])]
      exact out dest 0
    · contradiction
  | hsubst body value left right =>
    intro linear a t bs hit
    cases t <;> simp only [matchesAt,matchPatternReading] at hit <;> try contradiction
    rw [Pattern.freeFvarNames] at linear
    obtain ⟨one,selected,after⟩ := List.mem_flatMap.mp hit
    obtain ⟨rest,picked,merge⟩ := List.mem_filterMap.mp after
    obtain ⟨first,imageAt⟩ := left (d+1) (List.nodup_append.mp linear).1 selected
    obtain ⟨last,supply⟩ := right d (List.nodup_append.mp linear).2.1 picked
    obtain ⟨bound,combine⟩ := joined (f := r.action) first last linear merge
    refine ⟨bound,fun dest => ?_⟩
    obtain ⟨x,hx,ax⟩ := imageAt (dest ++ [0])
    obtain ⟨y,hy,ay⟩ := supply (dest ++ [1])
    obtain ⟨z,hz,az⟩ := combine ax ay
    refine ⟨z,?_,az⟩
    rw [term,term,matchesAt,matchPatternReading]
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_filterMap.mpr ⟨y,hy,hz⟩⟩
  | hcollection k ps rest ih =>
    intro linear a t bs hit
    cases t <;> simp only [matchesAt,matchPatternReading] at hit <;> try contradiction
    rename_i kind xs tail
    split at hit
    · rename_i agrees
      rw [Pattern.freeFvarNames] at linear
      have recursive : ∀ p ∈ ps, Sends r.action u v d p := fun p mem => ih p mem d
      simp only [term,args,matchesAt,matchPatternReading,agrees,ite_true]
      split at hit
      · rename_i vector
        simp only [ite_eq_left vector]
        cases rest with
        | none =>
          simp only [Option.toList_none,List.append_nil] at linear
          obtain ⟨keys,out⟩ := order_fixed recursive linear (a := a) (xs := xs) (i := 0) hit
          rw [Pattern.freeFvarNames,Option.toList_none,List.append_nil]
          exact ⟨keys,fun dest => out dest 0⟩
        | some x =>
          obtain ⟨one,selected,after⟩ := List.mem_filterMap.mp hit
          obtain ⟨y,read,merge⟩ := Option.bind_eq_some_iff.mp after
          obtain ⟨first,imageAt⟩ := order_fixed recursive (List.nodup_append.mp linear).1
            (a := a) (xs := xs.take ps.length) (i := 0) selected
          obtain ⟨bound,combine⟩ := joined (f := r.action) (rest := [(x,y)]) (right := [x])
            first (.refl _) linear merge
          refine ⟨bound,fun dest => ?_⟩
          obtain ⟨z,hz,az⟩ := imageAt dest 0
          obtain ⟨result,accepted,perm⟩ := combine az (List.Perm.refl _)
          refine ⟨result,?_,perm⟩
          simp only [List.length_map,← List.map_take,← List.map_drop]
          have recovered := reads _ _ (dest ++ [ps.length]) _ _ _ read
          rw [term,args] at recovered
          exact List.mem_filterMap.mpr ⟨z,hz,Option.bind_eq_some_iff.mpr ⟨_,recovered,accepted⟩⟩
      · rename_i bag
        simp only [ite_eq_right bag]
        obtain ⟨bound,all⟩ := arbitrary reads recursive linear
          (k := k) (a := a) (xs := xs) (i := 0) hit
        exact ⟨bound,fun dest => all dest 0⟩
    · contradiction

include named reads in
theorem read (d : Nat) (p x : Pattern) (linear : p.freeFvarNames.Nodup)
    {bs : Bindings} (seen : bs ∈ matchPatternReading Frame.agrees u [] d p x) :
    ∃ cs ∈ matchPatternReading Frame.agrees v [] d (term r.action p) (term r.action x),
      Assignment r.action bs cs := by
  obtain ⟨keys,replay⟩ := transport r named reads p d linear (x := x) (path := []) seen
  obtain ⟨cs,ok,pairs⟩ := replay []
  exact ⟨cs,ok,keys.symm.nodup linear,pairs⟩

include named in
theorem output {a b : Pattern} (same : Guarded.together a b) (d n : Nat) (pattern value : Pattern)
    (linear : pattern.freeFvarNames.Nodup) {bs : Bindings} {before after : Option Bindings}
    (seen : bs ∈ Inputs.schematic.outputs (implicitFrame a d) n pattern value before) :
    ∃ cs ∈ Inputs.schematic.outputs (implicitFrame b d) n (term r.action pattern)
      (term r.action value) after, Assignment r.action bs cs := by
  exact read r named (capture r named same) n pattern value linear seen

#print axioms read
#print axioms output

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Replies
