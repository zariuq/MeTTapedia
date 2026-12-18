module

public import Mettapedia.OSLF.MeTTaIL.PremiseQueries
import Mettapedia.GSLT.LanguageDef.BagNormalFormTyping
import Mettapedia.GSLT.LanguageDef.ContextSupport

/-!
# When structural comparison suffices for repeated captures

The first occurrence determines the spelling returned to the caller.
Each later occurrence must agree up to bound names. On terms with
canonical binder annotations the structural comparison gives exactly
the same list, with the same multiplicities and in the same order.

The argument applies to any occurrence reading that preserves
canonical annotations. It includes open terms and collection rests.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.Canonical

open Syntax Match
open Mettapedia.GSLT.LanguageDef.BagNormalForm (hasCanonicalBinderMetadataList_iff)
open Mettapedia.GSLT.LanguageDef.WellSorted (hasCanonicalBinderMetadata_liftBVars)

def Values (bs : Bindings) : Prop := ∀ b ∈ bs, b.2.hasCanonicalBinderMetadata = true

theorem cons {x : String} {t : Pattern} {bs : Bindings} :
    Values ((x,t) :: bs) ↔ t.hasCanonicalBinderMetadata = true ∧ Values bs := by
  simp [Values]

theorem merge {a b : Bindings} (left : Values a) (right : Values b) :
    mergeBindingsWith Frame.agrees a b = mergeBindings a b ∧
      ∀ c, mergeBindings a b = some c → Values c := by
  induction b generalizing a with
  | nil => exact ⟨rfl,fun _ h => Option.some.inj h ▸ left⟩
  | cons p xs ih =>
    obtain ⟨x,v⟩ := p
    obtain ⟨here,tail⟩ := cons.mp right
    simp only [mergeBindings, mergeBindingsWith,List.foldlM_cons]
    cases found : a.find? (·.1 == x) with
    | none => exact ih (cons.mpr ⟨here,left⟩) tail
    | some p =>
      have prior := left p (List.mem_of_find?_eq_some found)
      have eq : Frame.agrees p.2 v = (p.2 == v) := by
        rw [Frame.agrees,Pattern.eraseBinderMetadata_eq_self_of_canonical prior,
          Pattern.eraseBinderMetadata_eq_self_of_canonical here]
      obtain ⟨y,u⟩ := p
      simp only [eq] at *
      cases test : (u == v) with
      | false => exact ⟨rfl,fun c h => by contradiction⟩
      | true => exact ih left tail

structure Same (alpha literal : List Bindings) : Prop where
  agree : alpha = literal
  values : ∀ bs ∈ literal, Values bs

theorem Same.nil : Same [] [] := ⟨rfl,by simp⟩
theorem Same.unit : Same [[]] [[]] := ⟨rfl,by simp [Values]⟩

theorem Same.flat {α : Type} {xs : List α} {f g : α → List Bindings}
    (h : ∀ x ∈ xs, Same (f x) (g x)) : Same (xs.flatMap f) (xs.flatMap g) := by
  refine ⟨List.flatMap_congr fun x m => (h x m).agree,?_⟩
  intro b mem
  obtain ⟨x,m,k⟩ := List.mem_flatMap.mp mem
  exact (h x m).values b k

theorem Same.join {a b c d : List Bindings} (left : Same a b) (right : Same c d) :
    Same (a.flatMap fun x => c.filterMap (mergeBindingsWith Frame.agrees x))
      (b.flatMap fun x => d.filterMap (mergeBindingsWith (· == ·) x)) := by
  rw [left.agree,right.agree]
  apply Same.flat
  intro x m
  refine ⟨List.filterMap_congr ?_,?_⟩
  · intro y n
    exact (merge (left.values _ m) (right.values _ n)).1
  · intro z member
    obtain ⟨y,n,joined⟩ := List.mem_filterMap.mp member
    exact (merge (left.values _ m) (right.values _ n)).2 _ joined

/-- A reading may change scope or fail. It does not introduce display
names on the data it accepts. -/
def Preserves (ρ : OccurrenceReading) : Prop :=
  ∀ x path d v t, v.hasCanonicalBinderMetadata = true →
    ρ x path d v = some t → t.hasCanonicalBinderMetadata = true

theorem identity : Preserves identityReading := by
  intro _ _ _ _ _ h equal
  cases equal
  exact h

theorem move {c d : Nat} {s t : Pattern} (canon : s.hasCanonicalBinderMetadata)
    (ok : moveBVars c d s = some t) : t.hasCanonicalBinderMetadata := by
  unfold moveBVars at ok
  split at ok
  · cases ok
    simpa using canon
  · rw [Substitution.lowerBVars?_eq_some_iff] at ok
    rw [← ok,hasCanonicalBinderMetadata_liftBVars] at canon
    exact canon

theorem capture (pattern : Pattern) : Preserves (captureReading pattern) := by
  intro x _ d v t h ok
  unfold captureReading at ok
  dsimp only at ok
  split at ok
  · rw [Substitution.lowerBVars?_eq_some_iff] at ok
    rw [← ok,hasCanonicalBinderMetadata_liftBVars] at h
    exact h
  · cases ok

variable {ρ : OccurrenceReading} (proper : Preserves ρ)
include proper

theorem read (x : String) (path : List Nat) (d : Nat) (v : Pattern)
    (h : v.hasCanonicalBinderMetadata) :
    Same (readBinding ρ x path d v) (readBinding ρ x path d v) := by
  unfold readBinding
  cases c : ρ x path d v with
  | none => exact Same.nil
  | some t =>
    refine ⟨rfl,?_⟩
    simp [cons,proper x path d v t h c]
    exact by simp [Values]

private theorem residual (x : String) (path : List Nat) (d : Nat) (v : Pattern)
    (h : v.hasCanonicalBinderMetadata) {a b : List Bindings} (same : Same a b) :
    Same (a.filterMap fun bs => (ρ x path d v).bind fun t => mergeBindingsWith Frame.agrees bs [(x,t)])
      (b.filterMap fun bs => (ρ x path d v).bind fun t => mergeBindingsWith (· == ·) bs [(x,t)]) := by
  rw [same.agree]
  cases c : ρ x path d v with
  | none => simpa using Same.nil
  | some t =>
    have right : Values [(x,t)] := cons.mpr ⟨proper x path d v t h c,by simp [Values]⟩
    refine ⟨List.filterMap_congr ?_,?_⟩
    · intro bs mem
      exact (merge (same.values _ mem) right).1
    · intro bs mem
      obtain ⟨y,n,joined⟩ := List.mem_filterMap.mp mem
      exact (merge (same.values _ n) right).2 _ joined

omit proper

mutual
theorem matching (proper : Preserves ρ) (path : List Nat) (d : Nat) : ∀ (p t : Pattern), t.hasCanonicalBinderMetadata →
    Same (matchPatternReading Frame.agrees ρ path d p t)
      (matchPatternReading (· == ·) ρ path d p t)
  | .fvar x,t,h => read proper x path d t h
  | .bvar i,t,_ => by
    cases t <;> simp only [matchPatternReading] <;> try exact Same.nil
    split
    · exact Same.unit
    · exact Same.nil
  | .apply op ps,t,h => by
    cases t <;> simp only [matchPatternReading] <;> try exact Same.nil
    split
    · exact ordered proper path d 0 ps _ (hasCanonicalBinderMetadataList_iff.mp h)
    · exact Same.nil
  | .lambda _ p,t,h => by
    cases t <;> simp only [matchPatternReading] <;> try exact Same.nil
    exact matching proper _ _ p _ (Bool.and_eq_true_iff.mp h).2
  | .multiLambda _ _ p,t,h => by
    cases t <;> simp only [matchPatternReading] <;> try exact Same.nil
    split
    · exact matching proper _ _ p _ (Bool.and_eq_true_iff.mp h).2
    · exact Same.nil
  | .subst p q,t,h => by
    cases t <;> simp only [matchPatternReading] <;> try exact Same.nil
    exact Same.join (matching proper _ _ p _ (Bool.and_eq_true_iff.mp h).1)
      (matching proper _ _ q _ (Bool.and_eq_true_iff.mp h).2)
  | .collection k ps tail,t,h => by
    cases t <;> simp only [matchPatternReading] <;> try exact Same.nil
    rename_i kind ts _
    have ht : ∀ t ∈ ts, t.hasCanonicalBinderMetadata = true := hasCanonicalBinderMetadataList_iff.mp h
    split
    · split
      · cases tail with
        | none => exact ordered proper path d 0 ps _ ht
        | some x =>
          apply residual proper x
          · exact hasCanonicalBinderMetadataList_iff.mpr fun t m => ht t (List.mem_of_mem_drop m)
          · exact ordered proper path d 0 ps _ (fun t m => ht t (List.mem_of_mem_take m))
      · exact unordered proper path d 0 ps _ _ _ ht
    · exact Same.nil
termination_by structural p _ _ => p

theorem ordered (proper : Preserves ρ) (path : List Nat) (d i : Nat) : ∀ (ps ts : List Pattern),
    (∀ t ∈ ts, t.hasCanonicalBinderMetadata = true) →
    Same (matchArgsReading Frame.agrees ρ path d i ps ts)
      (matchArgsReading (· == ·) ρ path d i ps ts)
  | [],[],_ => Same.unit
  | [],_::_,_ | _::_,[],_ => Same.nil
  | p::ps,t::ts,h => by
    simp only [matchArgsReading]
    exact Same.join (matching proper _ d p t (h _ List.mem_cons_self))
      (ordered proper path d (i+1) ps ts (fun a m => h a (List.mem_cons_of_mem _ m)))
termination_by structural ps _ _ => ps

theorem unordered (proper : Preserves ρ) (path : List Nat) (d i : Nat) : ∀ (ps : List Pattern) (tail : Option String)
    (k : CollType) (ts : List Pattern), (∀ t ∈ ts, t.hasCanonicalBinderMetadata = true) →
    Same (matchBagReading Frame.agrees ρ path d i ps tail k ts)
      (matchBagReading (· == ·) ρ path d i ps tail k ts)
  | [],none,_,[],_ => Same.unit
  | [],none,_,_::_,_ => Same.nil
  | [],some x,k,ts,h => read proper x _ _ (.collection k ts none) (hasCanonicalBinderMetadataList_iff.mpr h)
  | p::ps,tail,k,ts,h => by
    simp only [matchBagReading]
    apply Same.flat
    rintro ⟨v,j⟩ mem
    have present : v ∈ ts := by
      obtain ⟨_,_,eq⟩ := List.mem_zipIdx mem
      rw [eq]
      exact List.getElem_mem _
    exact Same.join (matching proper _ d p v (h _ present))
      (unordered proper path d (i+1) ps tail k _ (fun a m => h a (List.mem_of_mem_eraseIdx m)))
termination_by structural ps _ _ _ _ => ps
end

#print axioms merge
#print axioms matching

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.Canonical
