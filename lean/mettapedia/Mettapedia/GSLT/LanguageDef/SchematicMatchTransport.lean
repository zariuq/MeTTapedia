module

public import Mettapedia.GSLT.LanguageDef.SymbolMapSimulation
public import Mettapedia.GSLT.LanguageDef.SymbolMapPlaces
public import Mettapedia.GSLT.LanguageDef.StructuralPatternBindingNaturality

/-!
# Transport of occurrence-sensitive matching

A constructor map can identify names. Such an identification can create
new matches. Each old match remains available in the original order,
including repeated choices of indistinguishable collection members.
The action on an occurrence is required only on successful readings.
Both the address and the binder depth are unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchematicTransport

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep
open StructuralRenamingSemantics (mapBindings mapBindings_cons mapBindings_nil find?_mapBindings)

variable (s : LanguageDefSymbolMap)

theorem erase (p : Pattern) :
    (mapPattern s p).eraseBinderMetadata = mapPattern s p.eraseBinderMetadata := by
  induction p using Pattern.inductionOn <;>
    simp only [mapPattern, Pattern.eraseBinderMetadata, mapPatternList_eq_map,
      Pattern.eraseBinderMetadataList_eq_map,List.map_map,Function.comp_def] <;>
    congr 1 <;> apply List.map_congr_left <;> assumption

def Compares (P Q : Pattern → Pattern → Bool) : Prop :=
  ∀ x y, P x y = true → Q (mapPattern s x) (mapPattern s y) = true

theorem agrees : Compares s Frame.agrees Frame.agrees := by
  intro x y h
  simp only [Frame.agrees,beq_iff_eq,erase] at h ⊢
  exact congrArg (mapPattern s) h

theorem equal : Compares s (· == ·) (· == ·) := by
  intro x y h
  exact beq_iff_eq.mpr (congrArg (mapPattern s) (beq_iff_eq.mp h))

def Reads (read next : OccurrenceReading) : Prop :=
  ∀ x path d v w, read x path d v = some w →
    next x path d (mapPattern s v) = some (mapPattern s w)

variable {s} {P Q : Pattern → Pattern → Bool} {read next : OccurrenceReading}

theorem Compares.merge (same : Compares s P Q) {a b c : Bindings}
    (ok : mergeBindingsWith P a b = some c) :
    mergeBindingsWith Q (mapBindings s a) (mapBindings s b) = some (mapBindings s c) := by
  induction b generalizing a with
  | nil => obtain rfl := Option.some.inj (show some a = some c from ok); rfl
  | cons h t ih =>
    obtain ⟨x,v⟩ := h
    simp only [mergeBindingsWith,mapBindings_cons,List.foldlM_cons,find?_mapBindings] at ok ⊢
    cases read : a.find? (·.1 == x) with
    | none =>
      rw [read] at ok
      exact ih (a := (x,v) :: a) ok
    | some h =>
      obtain ⟨_,u⟩ := h
      rw [read] at ok
      cases test : P u v with
      | false => simp [test] at ok
      | true =>
        simp only [test,ite_true] at ok
        simp only [Option.map_some,same u v test,ite_true]
        exact ih (a := a) ok

def Included (s : LanguageDefSymbolMap) (xs ys : List Bindings) :=
  (xs.map (mapBindings s)).Sublist ys

theorem Included.mem {xs ys} (h : Included s xs ys) {x} (hit : x ∈ xs) :
    mapBindings s x ∈ ys := List.Sublist.subset h (List.mem_map_of_mem hit)

theorem Included.extend {xs ys} {f g : Bindings → List Bindings}
    (h : Included s xs ys) (more : ∀ a, Included s (f a) (g (mapBindings s a))) :
    Included s (xs.flatMap f) (ys.flatMap g) := by
  unfold Included at h ⊢
  rw [List.map_flatMap]
  apply List.Sublist.trans _ (h.flatMap g)
  rw [List.flatMap_map]
  exact List.Sublist.flatMap_right _ (fun x _ => more x)

theorem Included.filter {xs ys} {f g : Bindings → Option Bindings}
    (h : Included s xs ys)
    (more : ∀ a b, f a = some b → g (mapBindings s a) = some (mapBindings s b)) :
    Included s (xs.filterMap f) (ys.filterMap g) := by
  rw [List.filterMap_eq_flatMap_toList,List.filterMap_eq_flatMap_toList]
  apply h.extend
  intro x
  cases hx : f x with
  | none => exact List.nil_sublist _
  | some y => rw [more x y hx]; exact .refl _

theorem Compares.join (same : Compares s P Q) {a b c d : List Bindings}
    (xs : Included s a b) (ys : Included s c d) :
    Included s (a.flatMap fun x => c.filterMap (mergeBindingsWith P x))
      (b.flatMap fun x => d.filterMap (mergeBindingsWith Q x)) :=
  xs.extend fun _ => ys.filter fun _ _ => same.merge

theorem Reads.binding (h : Reads s read next) (x path d v) :
    Included s (readBinding read x path d v) (readBinding next x path d (mapPattern s v)) := by
  unfold readBinding
  cases e : read x path d v with
  | none => exact List.nil_sublist _
  | some y => rw [h x path d v y e]; exact .refl _

mutual

theorem term (same : Compares s P Q) (h : Reads s read next) (path : List Nat) (d : Nat) :
    ∀ p t, Included s (matchPatternReading P read path d p t)
      (matchPatternReading Q next path d (mapPattern s p) (mapPattern s t))
  | .fvar x,t => h.binding x path d t
  | .bvar i,t => by
    cases t <;> simp only [mapPattern,matchPatternReading] <;> try exact List.nil_sublist _
    split <;> exact .refl _
  | .apply op ps,t => by
    cases t <;> simp only [mapPattern,matchPatternReading,mapPatternList_eq_map,List.length_map] <;>
      try exact List.nil_sublist _
    split
    · rename_i ok
      obtain ⟨sameName,length⟩ := Bool.and_eq_true_iff.mp ok
      obtain rfl := beq_iff_eq.mp sameName
      simp only [beq_self_eq_true,length,Bool.and_self,ite_true]
      exact ordered same h path d 0 ps _
    · exact List.nil_sublist _
  | .lambda _ p,t => by
    cases t <;> simp only [mapPattern,matchPatternReading] <;> try exact List.nil_sublist _
    exact term same h _ _ p _
  | .multiLambda _ _ p,t => by
    cases t <;> simp only [mapPattern,matchPatternReading] <;> try exact List.nil_sublist _
    split
    · exact term same h _ _ p _
    · exact List.nil_sublist _
  | .subst p q,t => by
    cases t <;> simp only [mapPattern,matchPatternReading] <;> try exact List.nil_sublist _
    exact same.join (term same h _ _ p _) (term same h _ _ q _)
  | .collection k ps tail,t => by
    cases t <;> simp only [mapPattern,matchPatternReading,mapPatternList_eq_map,List.length_map] <;>
      try exact List.nil_sublist _
    split
    · split
      · cases tail with
        | none => exact ordered same h path d 0 ps _
        | some x =>
          rw [← List.map_take,← List.map_drop]
          refine (ordered same h path d 0 ps _).filter ?_
          intro a result ok
          obtain ⟨v,hv,joined⟩ := Option.bind_eq_some_iff.mp ok
          have readv := h _ _ _ _ _ hv
          rw [mapPattern,mapPatternList_eq_map] at readv
          exact Option.bind_eq_some_iff.mpr ⟨_,readv,same.merge joined⟩
      · exact unordered same h path d 0 ps _ _ _
    · exact List.nil_sublist _
termination_by structural p _ => p

theorem ordered (same : Compares s P Q) (h : Reads s read next) (path : List Nat) (d i : Nat) :
    ∀ ps ts, Included s (matchArgsReading P read path d i ps ts)
      (matchArgsReading Q next path d i (ps.map (mapPattern s)) (ts.map (mapPattern s)))
  | [],[] => .refl _
  | [],_::_ | _::_,[] => List.nil_sublist _
  | p::ps,t::ts => by
    simp only [matchArgsReading,List.map_cons]
    exact same.join (term same h _ d p t) (ordered same h path d (i+1) ps ts)
termination_by structural ps _ => ps

theorem unordered (same : Compares s P Q) (h : Reads s read next) (path : List Nat) (d i : Nat) :
    ∀ ps tail k ts, Included s (matchBagReading P read path d i ps tail k ts)
      (matchBagReading Q next path d i (ps.map (mapPattern s)) tail k (ts.map (mapPattern s)))
  | [],tail,k,ts => by
    simp only [matchBagReading,List.map_nil]
    cases tail with
    | none =>
      cases ts <;> exact .refl _
    | some x =>
      simpa only [mapPattern,mapPatternList_eq_map] using
        h.binding x (path ++ [i]) d (.collection k ts none)
  | p::ps,tail,k,ts => by
    simp only [matchBagReading,List.map_cons,List.zipIdx_map,List.flatMap_map]
    unfold Included
    rw [List.map_flatMap]
    apply List.Sublist.flatMap_right
    rintro ⟨t,j⟩ _
    simp only [Prod.map,id,List.eraseIdx_map]
    exact same.join (term same h _ d p t) (unordered same h path d (i+1) ps tail k _)
termination_by structural ps _ _ _ => ps

end

#print axioms term

end Mettapedia.GSLT.LanguageDef.SchematicTransport
