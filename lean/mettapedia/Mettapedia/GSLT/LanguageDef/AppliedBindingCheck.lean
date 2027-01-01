module

public import Mettapedia.GSLT.LanguageDef.AppliedBindings
public import Mettapedia.GSLT.LanguageDef.WellSortedChecker

/-!
# Reconstructing a typed occurrence from the stored pattern

Check the ordered binding and use tuples separately. Only the binding
tuple has to be invertible. Recovering a body from a stored occurrence
and reading the stored occurrence of that body are inverse operations
on this domain. Unused binders retain their actual declared sorts.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.TypedSlots.Check

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open RuleBinding (recoverValue? recoverValue?_forward recoverValue?_context variableSpine?)
open WellSorted CollectionRun

variable {l : LanguageDef.Source} {f : FreeTypeContext} {ds A Δ Γ : List TypeExpr}
    {s : TypeExpr} {xs ys : List Pattern} {p : Pattern}

def object (l : LanguageDef.Source) (f : FreeTypeContext) (Γ : List TypeExpr) (s : TypeExpr)
    (p : Pattern) : Option (OpenPattern l f Γ s) :=
  if h : checkOpenPatternWellSorted l f Γ s p then some ⟨p,checkOpenPatternWellSorted_sound h⟩
  else none

theorem object_exact (p : Pattern) (v : OpenPattern l f Γ s) :
    object l f Γ s p = some v ↔ p = v.val := by
  constructor
  · intro h
    unfold object at h
    split at h
    · cases h; rfl
    · contradiction
  · rintro rfl
    rw [object,dite_eq_left (checkOpenPatternWellSorted_complete v.property)]

def tuple (l : LanguageDef.Source) (f : FreeTypeContext) (ds A Γ : List TypeExpr)
    (args : List Pattern) : Option (Ports l f ds A Γ) :=
  if width : args.length = ds.length then
    let field := fun i : Fin ds.length => args[i.val]'(by rw [width]; exact i.isLt)
    if typed : ∀ i : Fin ds.length, checkOpenPatternWellSorted l f (Γ ++ A) ds[i] (field i) then
      some fun i => ⟨field i,checkOpenPatternWellSorted_sound (typed i)⟩
    else none
  else none

theorem tuple_read (args : List Pattern) (ports : Ports l f ds A Γ)
    (h : tuple l f ds A Γ args = some ports) : args = (supplied ports).raw := by
  unfold tuple at h
  split at h
  · dsimp only at h
    split at h
    · cases h
      apply List.ext_getElem
      · simpa [TypedOccurrenceArguments.raw]
      · intro i hi hj
        simp [TypedOccurrenceArguments.raw,supplied]
    · contradiction
  · contradiction

theorem tuple_complete (ports : Ports l f ds A Γ) :
    tuple l f ds A Γ (supplied ports).raw = some ports := by
  have len : (supplied ports).raw.length = ds.length := by simp [TypedOccurrenceArguments.raw]
  rw [tuple,dite_eq_left len]
  dsimp only
  split
  · apply congrArg some
    funext i
    apply Subtype.ext
    simp [TypedOccurrenceArguments.raw,supplied]
  · rename_i denied
    exact False.elim (denied fun i => checkOpenPatternWellSorted_complete
      (by simpa [TypedOccurrenceArguments.raw,supplied] using (ports i).property))

theorem tuple_exact (args : List Pattern) (ports : Ports l f ds A Γ) :
    tuple l f ds A Γ args = some ports ↔ args = (supplied ports).raw :=
  ⟨tuple_read args ports, fun eq => eq.symm ▸ tuple_complete ports⟩

/-- An empty collection, an unbound value and a symbolic collection
are distinct even when there are no explicit members. -/
def cell (l : LanguageDef.Source) (f : FreeTypeContext) (A Δ Γ : List TypeExpr) (s : TypeExpr)
    (ds : List TypeExpr) (xs ys : List Pattern) (p : Pattern) : Option (Cell l f A Γ s) := do
  let left ← tuple l f ds A Δ xs
  let right ← tuple l f ds A Γ ys
  if inv : (variableSpine? Δ.length (supplied left).raw).isSome then
    let v ← recoverValue? ds A.length Δ.length xs p
    let body ← object l f (ds ++ A) s v.body
    return ⟨ds,Δ,body,left,inv,right⟩
  else none

theorem cell_read (c : Cell l f A Γ s) (h : cell l f A Δ Γ s ds xs ys p = some c) :
    Δ = c.origin ∧ ds = c.ds ∧ xs = (supplied c.binders).raw ∧ ys = c.inputs ∧ p = c.captured.val := by
  simp only [cell,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨left,hl,right,hr,h⟩ := h
  split at h
  · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨v,recover,body,read,done⟩ := h
    cases done
    have forward := recoverValue?_forward _ _ _ _ _ _ recover
    have scope := recoverValue?_context _ _ _ _ _ _ recover
    obtain ⟨ds',n,b⟩ := v
    change ds' = ds ∧ n = A.length at scope
    obtain ⟨rfl,rfl⟩ := scope
    have bodyEq : b = body.val := (object_exact _ body).mp read
    have inEq := tuple_read _ _ hl
    subst b xs
    exact ⟨rfl,rfl,rfl,tuple_read _ _ hr,Option.some.inj (forward.symm.trans (plug_exact left body))⟩
  · contradiction

theorem cell_complete (c : Cell l f A Γ s) :
    cell l f A c.origin Γ s c.ds (supplied c.binders).raw c.inputs c.captured.val = some c := by
  have inv : (variableSpine? c.origin.length (supplied c.binders).raw).isSome := c.invertible
  have output : tuple l f c.ds A Γ c.inputs = some c.args := tuple_complete _
  have obj : object l f (c.ds ++ A) s c.closure.body = some c.body :=
    (object_exact _ _).mpr rfl
  simp only [cell,tuple_complete,output,inv,↓reduceDIte,Option.bind_eq_bind,Option.bind_some,
    c.recover,obj]
  rfl

theorem cell_exact (c : Cell l f A Γ s) :
    cell l f A Δ Γ s ds xs ys p = some c ↔
      Δ = c.origin ∧ ds = c.ds ∧ xs = (supplied c.binders).raw ∧ ys = c.inputs ∧ p = c.captured.val := by
  constructor
  · exact cell_read c
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    exact cell_complete c

end Mettapedia.GSLT.LanguageDef.TypedSlots.Check
