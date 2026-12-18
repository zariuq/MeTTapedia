module

public import Mettapedia.GSLT.Compilation.Correctness.FreeNames

/-!
# A fresh opening preserves the list of matches

Transport through the matcher is simultaneous in its two occurrence
readings. A comparison can depend on the assignment already known to
the caller. Every unordered choice survives at its own position.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FreeNames

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Mettapedia.GSLT.LanguageDef.Pattern (renameFVars)

variable (σ : Equiv.Perm String)

def Reads (r r' : OccurrenceReading) : Prop :=
  ∀ x path d t, r' x path d (renameFVars σ t) = (r x path d t).map (renameFVars σ)

variable {σ} {eq : Pattern → Pattern → Bool} {r r' : OccurrenceReading}
  (stable : ∀ x y, eq (renameFVars σ x) (renameFVars σ y) = eq x y)

theorem captured (h : Reads σ r r') (x : String) (path : List Nat) (d : Nat) (t : Pattern) :
    readBinding r' x path d (renameFVars σ t) = (readBinding r x path d t).map (values σ) := by
  rw [readBinding,readBinding,h]
  cases r x path d t <;> rfl

include stable in
theorem pairs {a b c d : List Bindings}
    (left : b = a.map (values σ)) (right : d = c.map (values σ)) :
    (b.flatMap fun x => d.filterMap (mergeBindingsWith eq x)) =
      (a.flatMap fun x => c.filterMap (mergeBindingsWith eq x)).map (values σ) := by
  subst b d
  simp only [List.map_flatMap,List.map_filterMap,List.flatMap_map,List.filterMap_map,
    Function.comp_def,merge σ stable]

include stable in
mutual
theorem matching (natural : Reads σ r r') (path : List Nat) (d : Nat) :
    ∀ p t, matchPatternReading eq r' path d p (renameFVars σ t) =
      (matchPatternReading eq r path d p t).map (values σ)
  | .fvar x, t => by
    rw [matchPatternReading,matchPatternReading]
    exact captured natural ..
  | .bvar _, t => by
    cases t <;> simp [matchPatternReading,renameFVars,apply_ite,values]
  | .apply _ ps, t => by
    cases t <;> simp only [renameFVars,matchPatternReading,List.map_nil,List.length_map]
    split
    · exact arguments natural path d 0 ps _
    · rfl
  | .lambda _ b, t => by
    cases t <;> simp only [renameFVars,matchPatternReading,List.map_nil,matching natural _ _ b]
  | .multiLambda _ _ b, t => by
    cases t <;> simp only [renameFVars,matchPatternReading,List.map_nil]
    split
    · exact matching natural _ _ b _
    · rfl
  | .subst b v, t => by
    cases t <;> simp only [renameFVars,matchPatternReading,List.map_nil]
    exact pairs stable (matching natural _ _ b _) (matching natural _ _ v _)
  | .collection k ps rest, t => by
    cases t <;> simp only [renameFVars,matchPatternReading,List.map_nil]
    rename_i actual ts tail
    split
    · split
      · cases rest with
        | none => exact arguments natural _ _ _ ps _
        | some x =>
          simp only [← List.map_take,← List.map_drop,arguments natural _ _ 0 ps,List.filterMap_map,List.map_filterMap]
          have step := natural x (path ++ [ps.length]) d (.collection .vec (ts.drop ps.length) none)
          rw [renameFVars] at step
          simp only [Function.comp_def,step,Option.map_bind,Option.bind_map]
          congr 1
          funext bs
          apply congrArg
          funext v
          exact merge σ stable bs [(x,v)]
      · exact bag natural path d 0 ps rest k _
    · rfl
termination_by structural p => p

theorem arguments (natural : Reads σ r r') (path : List Nat) (d i : Nat) :
    ∀ ps ts, matchArgsReading eq r' path d i ps (ts.map (renameFVars σ)) =
      (matchArgsReading eq r path d i ps ts).map (values σ)
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | p :: ps, t :: ts => by
    rw [List.map_cons,matchArgsReading,matchArgsReading]
    exact pairs stable (matching natural _ _ p t) (arguments natural path d (i+1) ps ts)
termination_by structural ps => ps

theorem bag (natural : Reads σ r r') (path : List Nat) (d i : Nat) :
    ∀ ps rest k ts, matchBagReading eq r' path d i ps rest k (ts.map (renameFVars σ)) =
      (matchBagReading eq r path d i ps rest k ts).map (values σ)
  | [], none, k, ts => by cases ts <;> rfl
  | [], some x, k, ts => by
    rw [matchBagReading,matchBagReading]
    simpa only [renameFVars] using captured natural x (path ++ [i]) d (.collection k ts none)
  | p :: ps, rest, k, ts => by
    rw [matchBagReading,matchBagReading,List.map_flatMap,List.zipIdx_map,List.flatMap_map]
    apply List.flatMap_congr
    rintro ⟨v,j⟩ _
    dsimp only [Prod.map,id]
    rw [List.eraseIdx_map]
    exact pairs stable (matching natural _ _ p v) (bag natural path d (i+1) ps rest k _)
termination_by structural ps => ps
end

#print axioms matching


/-- The free names actually written in the argument lists of a
binding declaration. -/
def spelling (spec : RuleBindingSpec) : List String :=
  spec.occurrences.flatMap fun p => p.arguments.flatMap Substitution.freeVars

def Fixes (σ : Equiv.Perm String) (xs : List String) : Prop := ∀ x ∈ xs, σ x = x

theorem Fixes.append {xs ys} (h : Fixes σ (xs ++ ys)) : Fixes σ xs ∧ Fixes σ ys :=
  ⟨fun x m => h x (List.mem_append_left _ m), fun x m => h x (List.mem_append_right _ m)⟩

theorem Fixes.part {α : Type} {xs : List α} {support : α → List String}
    (h : Fixes σ (xs.flatMap support)) {x : α} (m : x ∈ xs) :
    Fixes σ (support x) := fun y hy => h y (List.mem_flatMap.mpr ⟨x,m,hy⟩)

theorem Fixes.still {ps : List Pattern} (h : Fixes σ (ps.flatMap Substitution.freeVars)) :
    ps.map (renameFVars σ) = ps :=
  List.map_congr_left (g := id) (fun _ m => Control.renameFVars_fresh _ _ (h.part m)) |>.trans (List.map_id _)

open DeclaredInstantiation (bindingArguments? firstOccurrence?)
open CaptureBindingSpec (captureSpine)

theorem spine_names (σ : Equiv.Perm String) (c d : Nat) :
    (captureSpine c d).map (renameFVars σ) = captureSpine c d := by
  simp [captureSpine,List.map_map,Function.comp_def,renameFVars]

variable {rul : RewriteRule} {decl : RuleBindingSpec}

theorem Fixes.occurrence (h : Fixes σ (spelling decl)) {x site path args}
    (atSite : arguments? rul decl x site path = some args) :
    args.map (renameFVars σ) = args := by
  unfold arguments? at atSite
  obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp atSite
  obtain ⟨_,_,end_⟩ := Option.bind_eq_some_iff.mp later
  dsimp only at end_
  split at end_
  · split at end_ <;> cases end_
    rfl
  · rename_i op ops
    split at end_ <;> cases end_
    have member : op ∈ decl.occurrences := by
      exact (List.mem_filter.mp (ops.symm ▸ (List.mem_singleton_self op))).1
    exact (h.part member).still
  · contradiction

theorem Fixes.binding (h : Fixes σ (spelling decl)) {x d args}
    (read : bindingArguments? rul decl d x = some args) :
    args.map (renameFVars σ) = args := by
  rw [bindingArguments?] at read
  split at read
  · exact h.occurrence read
  · cases read
    exact spine_names ..

theorem Fixes.declared (h : Fixes σ (spelling decl)) (rule : RewriteRule) :
    Reads σ (declaredReading rule decl) (declaredReading rule decl) := by
  intro x path d v
  simp only [declaredReading,reach,recover_at,Option.bind_eq_bind]
  cases dependencies? decl x with
  | none => rfl
  | some ds =>
    simp only [Option.bind_some]
    cases arguments? rule decl x .left path with
    | none => rfl
    | some args =>
      simp only [Option.bind_some,Option.bind_map,Option.map_bind,Function.comp_def]
      apply congrArg
      funext body
      cases read : bindingArguments? rule decl ((captureDepth x 0 rule.left).getD 0) x with
      | none => rfl
      | some params =>
        have law := instantiate σ body body.ambient ((captureDepth x 0 rule.left).getD 0) params
        rw [h.binding read] at law
        exact law

theorem atSite (σ : Equiv.Perm String) (s : Pattern) :
    Reads σ (Inputs.atBinding s) (Inputs.atBinding s) :=
  fun _ _ _ _ => move ..

def specNames (r : RewriteRule) : List String := r.bindings.toList.flatMap spelling

theorem Fixes.left (h : Fixes σ (specNames rul)) :
    Reads σ (Inputs.schematic.leftValue rul) (Inputs.schematic.leftValue rul) := by
  intro x path d t
  cases b : rul.bindings with
  | none => simp only [Inputs.leftValue,b]; exact atSite σ _ ..
  | some decl =>
    have known : Fixes σ (spelling decl) := by simpa [specNames,b] using h
    simp only [Inputs.leftValue,b]
    split
    · exact atSite σ _ ..
    · rw [ruleReading,b]
      exact known.declared rul ..

theorem Fixes.initial (h : Fixes σ (specNames rul)) (s : Pattern) :
    Inputs.schematic.matchLeft rul (renameFVars σ s) =
      (Inputs.schematic.matchLeft rul s).map (values σ) :=
  matching (agrees σ) h.left ..

#print axioms Fixes.initial

end Mettapedia.GSLT.Compilation.Correctness.FreeNames
