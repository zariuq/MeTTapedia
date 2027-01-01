module

public import Mettapedia.OSLF.MeTTaIL.BindingSupply

/-!
# Reading a relation at its declared columns

A query may have explicit occurrence annotations even when every input
and reply remains at the root. Check the actual passages at each port.
A query with no operands needs no property of the provider. Otherwise a
provider which echoes its inputs permits structural comparison on them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.QueryColumns

open Syntax Match Engine BindingSupply RootQueries

def stationary : Passage → Bool
  | .keep | .move 0 0 | .apply [] 0 [] 0 [] _ => true
  | _ => false

theorem at_root {f : Frame} {bs : Bindings} {p : Passage} (ok : stationary p) (v : Pattern) :
    p.act v = some v ∧ (f.resolveUse bs p).act v = some v := by
  unfold stationary at ok
  split at ok
  · exact ⟨rfl,rfl⟩
  · simp [Frame.resolveUse,Passage.act,moveBVars,Substitution.liftBVars_zero]
  · exact ⟨Passage.at_spine [] _ _,Passage.at_spine [] 0 _⟩
  · contradiction

def ports (f : Frame) : Nat → List String → Bool
  | _, [] => true
  | i,x::xs =>
    stationary (f.forward i x [] 0) && stationary (f.backward i x [] 0) && ports f (i+1) xs

variable {f : Frame} {bs : Bindings} {i : Nat} {xs : List String}

theorem offer (depth : f.depth = 0) (ok : ports f i xs) :
    f.offer bs i (xs.map .fvar) = some (ask bs xs) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨⟨send,_⟩,more⟩ := by simpa only [ports,Bool.and_eq_true] using ok
    simp only [List.map_cons,Frame.offer,depth,Frame.instantiate,ih more,ask,applyBindings]
    cases bs.find? (·.1 == x) with
    | none => rfl
    | some pair =>
      cases pair
      simp only [Frame.sending,(at_root (bs := bs) (f := f) send _).2]
      rfl

theorem receive {x : String} (depth : f.depth = 0)
    (send : stationary (f.forward i x [] 0)) (back : stationary (f.backward i x [] 0))
    (v : Pattern) : f.receive bs i (.fvar x) v = field .schematic bs x v := by
  simp only [Frame.receive,field,depth]
  cases bs.lookup x with
  | some t =>
    simp only [Frame.sending,(at_root (bs := bs) (f := f) send _).2, Inputs.equality,Option.any_some]
    rfl
  | none =>
    simp [Frame.readback,matchPatternReading,readBinding,(at_root (bs := bs) (f := f) back _).1]

theorem accept (depth : f.depth = 0) (ok : ports f i xs) (ts : List Pattern) :
    f.readFields bs i (xs.map .fvar) ts = fields .schematic bs xs ts := by
  induction xs generalizing i ts bs with
  | nil => cases ts <;> simp [Frame.readFields,fields]
  | cons x xs ih =>
    cases ts with
    | nil => simp [Frame.readFields,fields]
    | cons t ts =>
      obtain ⟨⟨send,back⟩,more⟩ := by simpa only [ports,Bool.and_eq_true] using ok
      rw [List.map_cons,Frame.readFields,fields,receive depth send back]
      simp only [ih more]
      rfl

def check (f : Frame) (n : String) (ps : List Pattern) : Bool :=
  f.depth == 0 && Columns ps && ports f 0 (Pattern.freeFvarNamesList ps) &&
    (ps.isEmpty || n != "eq")

variable {n : String} {ps : List Pattern} {l : LanguageDef.Source} {env : RelationEnv} {out : Bindings}

theorem compare (ok : check f n ps) (service : ps = [] ∨ Echoes env) :
    out ∈ Guard.observe (some f) env l bs (.relationQuery n ps) ↔
      out ∈ relationQueryStep env l bs n ps := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,List.isEmpty_iff,bne_iff_ne] at ok
  obtain ⟨⟨⟨depth,columns⟩,ready⟩,usable⟩ := ok
  obtain ⟨names,rfl,nd⟩ := RootQueries.columns columns
  rw [free_fields] at ready
  have builtin : builtinRelationTuples l n (ask bs names) = [] := by
    rcases usable with empty | ne
    · simp [ask,empty,builtinRelationTuples]
    · rw [builtinRelationTuples]
      intro _ _ equal _
      exact ne equal
  have echo : ∀ t ∈ env.tuples n (ask bs names), Preserves .schematic .literal (ask bs names) t := by
    rcases service with none | echoes
    · simp [ask,none,Preserves]
    · exact echoes n _
  rw [Guard.read_query,Guard.query,Guard.provided,Guard.offer,offer depth ready]
  unfold relationQueryStep
  simp only [ask] at builtin ⊢
  simp only [builtin,List.nil_append,Guard.accept,accept depth ready, ← fields_literal,List.mem_flatMap]
  apply exists_congr
  intro t
  apply and_congr_right
  intro m
  exact ⟨fun h => List.filterMap_subset (mergeBindings bs) (fields_mono nd (echo t m)) h,
    fun h => List.filterMap_subset (mergeBindings bs)
      (fields_mono nd (literal_preserves (ask bs names) t)) h⟩

theorem supplied {a b : Bindings} {slots : List Slot} (held : Satisfies a slots)
    (ok : check f n ps) (hit : b ∈ relationQueryStep env l a n ps) :
    Satisfies b (slots ++ offered (Pattern.freeFvarNamesList ps)) := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨names,rfl,_⟩ := RootQueries.columns ok.1.1.2
  rw [free_fields]
  exact held.query hit

#print axioms compare

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.QueryColumns
