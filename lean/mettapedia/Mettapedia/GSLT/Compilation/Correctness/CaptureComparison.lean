module

public import Mettapedia.GSLT.Compilation.Correctness.DeclaredRuleCheck

/-!
# Comparing implicit weakening with declared application

Some clients use the left pattern as the only source of depths. Others
also record premise origins. The comparison accepts either table. It
decides agreement of the two readings at a particular occurrence by
testing exactly the parameters and ambient positions read by its body.

A local difference need not survive a surrounding explicit substitution.
The local test is exact before inserting the result into its context.
Passing all the tests suffices for agreement of the complete result.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CaptureComparison

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep OccurrenceDependencies
open Mettapedia.GSLT.LanguageDef WellSorted TypedSlots
open Substitution (liftBVars liftBVarsList_eq_map liftBVars_zero)
open ScopedPatterns TypedTemplate

variable (sites : Pattern) (bs : Bindings)

def level : Annotate (String × ℕ) := fun x _ d => (x,d)

def implicitWriter : Writer (String × ℕ) where
  value slot := some (applyBindingsScoped sites bs slot.2 (.fvar slot.1))
  rest kind slot := some (restSplice sites bs slot.2 kind (some slot.1))

def implicitReader : Reader := ⟨String × ℕ,implicitWriter sites bs,level⟩

theorem suffix (k : CollType) (rest : Option String) (path : List ℕ) (d : ℕ) :
    (implicitWriter sites bs).suffix k (rest.map fun x => level x path d) =
      some (restSplice sites bs d k rest) := by
  cases rest <;> rfl

mutual
theorem evaluate : ∀ (path : List ℕ) (d : ℕ) (p : Pattern),
    build (implicitWriter sites bs) (lowerAt level path d p) =
      some (applyBindingsScoped sites bs d p)
  | _,_,.fvar _ => rfl
  | _,_,.bvar _ => rfl
  | path,d,.apply label xs => by
    rw [lowerAt,build,arguments path d 0 xs]
    rfl
  | path,d,.lambda n t => by
    rw [lowerAt,build,evaluate (path ++ [0]) (d+1) t]
    rfl
  | path,d,.multiLambda n ns t => by
    rw [lowerAt,build,evaluate (path ++ [0]) (d+n) t]
    rfl
  | path,d,.subst t v => by
    rw [lowerAt,build,evaluate (path ++ [0]) (d+1) t,evaluate (path ++ [1]) d v]
    rfl
  | path,d,.collection k xs rest => by
    rw [lowerAt,build,arguments path d 0 xs,suffix]
    rfl
termination_by structural _ _ p => p

theorem arguments : ∀ (path : List ℕ) (d i : ℕ) (ps : List Pattern),
    buildList (implicitWriter sites bs) (lowerList level path d i ps) =
      some (applyBindingsScopedList sites bs d ps)
  | _,_,_,[] => rfl
  | path,d,i,p::ps => by
    rw [lowerList,buildList,evaluate (path ++ [i]) d p,arguments path d (i+1) ps]
    rfl
termination_by structural _ _ _ ps => ps
end

variable {bs} {x : String} {d : ℕ} {p : Pattern} {k : CollType} {xs : List Pattern}

def shift (x : String) (d : ℕ) := d - (captureDepth x 0 sites).getD d

theorem at_variable (found : bs.lookup x = some p) (d : ℕ) :
    applyBindingsScoped sites bs d (.fvar x) = liftBVars 0 (shift sites x d) p := by
  obtain ⟨⟨key,w⟩, got,rfl⟩ := Option.map_eq_some_iff.mp found
  rw [applyBindingsScoped,got,shift]
  cases captureDepth x 0 sites with
  | none => simp [liftBVars_zero]
  | some => rfl

/-- This comparison includes unresolved remainders. -/
theorem at_remainder (found : bs.lookup x = some p) :
    restSplice sites bs d k (some x) = (xs,none) ↔
      liftBVars 0 (shift sites x d) p = .collection k xs none := by
  obtain ⟨⟨key,w⟩, got,rfl⟩ := Option.map_eq_some_iff.mp found
  rw [restSplice,got]
  cases w <;> simp only [liftBVars, reduceCtorEq, Prod.mk.injEq, and_false]
  · split <;> simp
  rename_i actual ys tail
  cases tail with
  | some => simp
  | none =>
    by_cases same : actual = k
    · subst actual
      rw [shift]
      cases captureDepth x 0 sites <;> simp [liftBVarsList_eq_map,map_liftBVars_zero]
    · simp [same]

variable {l : LanguageDef.Source} {f : FreeTypeContext} {A Γ : List TypeExpr} {s : TypeExpr}
    (c : Cell l f A Γ s)

/-- The first body index that would change. This does not construct
either candidate result. -/
def disagreement (x : String) : Option ℕ :=
  conflict c.body.val
    (raised (shift sites x Γ.length) (CollectionRun.plug c.binders).assignment)
    (CollectionRun.plug c.args).assignment

theorem agreement (x : String) :
    disagreement sites c x = none ↔
      liftBVars 0 (shift sites x Γ.length) c.captured.val = c.output.val := by
  rw [disagreement,conflict_none,substitute_raised]
  rfl

theorem variable_iff (found : bs.lookup x = some c.captured.val) :
    disagreement sites c x = none ↔
      applyBindingsScoped sites bs Γ.length (.fvar x) = c.output.val := by
  rw [agreement,at_variable sites found]

theorem remainder_iff (found : bs.lookup x = some c.captured.val)
    (exposed : c.output.val = .collection k xs none) :
    disagreement sites c x = none ↔ restSplice sites bs Γ.length k (some x) = (xs,none) := by
  rw [agreement,exposed,at_remainder sites found]

variable {c}

theorem agrees (found : bs.lookup x = some c.captured.val) (ok : disagreement sites c x = none)
    (path : List ℕ) :
    Presents (implicitReader sites bs).write ((implicitReader sites bs).mark x path Γ.length)
      c.output.val := by
  refine ⟨congrArg some ((variable_iff sites c found).mp ok),?_⟩
  intro k xs shape
  exact congrArg some ((remainder_iff sites c found shape).mp ok)

end Mettapedia.GSLT.Compilation.Correctness.CaptureComparison
