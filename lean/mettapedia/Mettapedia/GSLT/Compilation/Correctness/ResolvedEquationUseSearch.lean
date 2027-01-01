module

public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationUsePorts
import all Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationConversion
import Mathlib.Data.List.Flatten

/-! # Searching for typed equation uses

Save the actual substitutions of the existing conditional search
before projecting the result. The ordered word projects exactly to
the original output word. The object checks can therefore remove a
particular ill-sorted return without removing another return to the
same term. The same receipt is retained across finite tables.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations.Use

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ScopedEquationExecution (Orientation)
open ScopedPremiseCorrespondence.ToTransform (Image)
open EquationFirings (Reading)
open TypedOccurrences (Typing)
open Control.FairOccurrenceEnumeration (Enumerates)
open EquationClosure (Theory)

def tagged {A B C : Type} (xs : List A) (tag : A → B) (emit : A → Option C) : List (B × C) :=
  xs.filterMap fun x => (emit x).map (fun c => (tag x,c))

private theorem forget {A B C : Type} (xs : List A) (tag : A → B) (emit : A → Option C) :
    (tagged xs tag emit).map Prod.snd = xs.filterMap emit := by
  simp [tagged,List.map_filterMap,Function.comp_def]

private theorem filter_forget {A B : Type} (xs : List (A × B)) (good : B → Bool) :
    (xs.filter fun x => good x.2).map Prod.snd = (xs.map Prod.snd).filter good :=
  (List.filter_map ..).symm

variable {size : Nat} (image : Image size) (values : List Pattern) (give : ScopedSearch.Supply)
  (n depth : Nat) (s : Pattern)

def emitted : Reading → List (Receipt × Pattern)
  | .disabled => []
  | .rule domain code =>
    if domain.accepts depth s then
      (ScopedPatterns.run code.left s).flatMap fun i =>
        (tagged (ConditionalSearch.finish image values give n code.tests i)
          (Receipt.rule i) (ScopedPatterns.emit code.right)).filter (fun x => domain.accepts depth x.2)
    else []
  | .scoped mode spec left ts right =>
    if s.isWellScopedAt depth then
      (EquationPatterns.collect mode depth [] left s).flatMap fun c =>
        let initial := EquationClosure.arguments mode c
        let actual := if ts.isEmpty then [(initial,c)] else
          tagged (ConditionalSearch.finish image values give n ts initial)
            id (EquationClosure.reconcile mode spec depth c)
        (tagged actual (fun z => Receipt.declared c z.1 z.2)
          (fun z => EquationPatterns.instantiate right depth z.2)).filter
            (fun x => x.2.isWellScopedAt depth)
    else []

/-- Before type checking, order and multiplicity agree at every bound. -/
theorem projection (reading : Reading) :
    (emitted image values give n depth s reading).map Prod.snd =
      ConditionalSearch.outputs image values give n depth s reading := by
  cases reading with
  | disabled => rfl
  | rule domain code =>
    simp only [emitted,ConditionalSearch.outputs]
    split
    · simp only [List.map_flatMap,filter_forget,forget]
    · rfl
  | «scoped» mode spec left ts right =>
    simp only [emitted,ConditionalSearch.outputs]
    split
    · rw [List.map_flatMap]
      apply List.flatMap_congr
      intro c _
      rw [filter_forget,forget]
      split
      · rfl
      · rw [← forget _ id (EquationClosure.reconcile mode spec depth c),List.filterMap_map]
        rfl
    · rfl

private theorem no_conditions (ini : Bindings) :
    ConditionalSearch.finish image values give n [] ini = [ini] := rfl

theorem emitted_at (t : Pattern) (reading : Reading) (d : Receipt) :
    (d,t) ∈ emitted image values give n depth s reading ↔
      FiredWith (fun ts i o => o ∈ ConditionalSearch.finish image values give n ts i)
        depth s t reading d := by
  cases reading with
  | disabled => cases d <;> simp [emitted,FiredWith]
  | rule domain code =>
    by_cases valid : domain.accepts depth s = true <;> cases d <;>
      simp [emitted,valid,FiredWith,tagged,List.mem_filterMap,Option.map_eq_some_iff]
    grind
  | «scoped» mode spec left ts right =>
    by_cases valid : s.isWellScopedAt depth = true
    · cases ts <;> cases d <;>
        simp only [emitted,valid,List.isEmpty_nil,List.isEmpty_cons,no_conditions,↓reduceIte,
          FiredWith,tagged,List.mem_flatMap,
          List.mem_filter,List.mem_filterMap,Option.map_eq_some_iff,Prod.mk.injEq,Receipt.declared.injEq,
          List.mem_singleton,true_and,Bool.false_eq_true] <;> grind
    · cases d <;> simp [emitted,valid,FiredWith]

theorem emitted_exact {T : Theory} (covers : ∀ t, Enumerates (fun n => give n t) (T.r t))
    (reading : Reading) :
    Enumerates (fun n => emitted image values give n depth s reading)
      (fun z => FiredWith (ConditionalExecution.finish T image) depth s z.2 reading z.1) := by
  constructor
  · rintro k ⟨d,t⟩ h
    rw [emitted_at] at h
    cases reading <;> cases d <;> try contradiction
    · obtain ⟨hs,ht,hit,done,out⟩ := h
      exact ⟨hs,ht,hit,(ConditionalSearch.finished covers image values _ _).sound k _ done,out⟩
    · obtain ⟨hs,ht,hit,done,reconcile,out⟩ := h
      exact ⟨hs,ht,hit,(ConditionalSearch.finished covers image values _ _).sound k _ done,reconcile,out⟩
  · rintro ⟨d,t⟩ h
    cases reading <;> cases d <;> try contradiction
    · obtain ⟨hs,ht,hit,done,out⟩ := h
      obtain ⟨k,seen⟩ := (ConditionalSearch.finished covers image values _ _).complete _ done
      exact ⟨k,fun m le => (emitted_at ..).mpr ⟨hs,ht,hit,seen m le,out⟩⟩
    · obtain ⟨hs,ht,hit,done,reconcile,out⟩ := h
      obtain ⟨k,seen⟩ := (ConditionalSearch.finished covers image values _ _).complete _ done
      exact ⟨k,fun m le => (emitted_at ..).mpr ⟨hs,ht,hit,seen m le,reconcile,out⟩⟩

variable {notationLanguage l : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l}
  {judge : Typing} (inspect : Check judge) (env : Engine.RelationEnv) (Γ : List TypeExpr)
  (x : Pattern) (B : Tables notationLanguage R)

def formed (v : Visit notationLanguage R) (side : Orientation) (t : Pattern) (d : Receipt) :
    OpenTypingSearch.Test (Formed v side judge Γ x t d) := by
  cases h : formation v side with
  | error msg => exact .impossible (by rintro ⟨_,eq,_⟩; rw [h] at eq; contradiction)
  | ok f => exact (typed Γ inspect f x t d).via (by simp [Formed,h])

def readings (k : Nat) : List (Visit notationLanguage R × Orientation × Receipt × Pattern) :=
  B.equations.flatMap fun v =>
    [Orientation.forward,.reverse].flatMap fun side =>
      let rows := emitted (RelationReads.image env B.language) [x]
        (ConditionalSearch.representatives [x] env B.language) k Γ.length x (v.compiled.atSide side)
      (rows.filter fun z => (formed inspect Γ x v side z.2 z.1).run k).map
        (fun z => (v,side,z))

def erase (z : Visit notationLanguage R × Orientation × Receipt × Pattern) :=
  (z.1,z.2.1,z.2.2.2)

theorem readings_sublist (k : Nat) :
    List.Sublist ((readings inspect env Γ x B k).map erase) (B.readings env Γ.length x k) := by
  rw [readings,Tables.readings,List.map_flatMap]
  apply List.Sublist.flatMap_right
  intro v _
  rw [List.map_flatMap]
  apply List.Sublist.flatMap_right
  intro dir _
  rw [← projection,List.map_map,List.map_map]
  exact (List.filter_sublist ..).map _

theorem readings_exact :
    Enumerates (readings inspect env Γ x B)
      (fun z => z.1 ∈ B.equations ∧ Instance z.1 z.2.1 judge Γ x z.2.2.2 z.2.2.1 env
        B.language (equivalentSetoid env B.language)) := by
  have observed (v : Visit notationLanguage R) (side : Orientation) :=
    emitted_exact (RelationReads.image env B.language) [x]
      (ConditionalSearch.representatives [x] env B.language) Γ.length x
      (ConditionalSearch.representatives_exact [x] env B.language) (v.compiled.atSide side)
  constructor
  · intro k z seen
    obtain ⟨v,present,here⟩ := List.mem_flatMap.mp seen
    obtain ⟨dir,_,found⟩ := List.mem_flatMap.mp here
    obtain ⟨⟨d,t⟩,member,rfl⟩ := List.mem_map.mp found
    obtain ⟨emitted,checked⟩ := List.mem_filter.mp member
    have fired := (observed v dir).sound k (d,t) emitted
    dsimp only at fired checked
    obtain ⟨p,fire,rfl,ready⟩ := (firing_iff ..).mp fired
    exact ⟨present,(instance_iff ..).mpr
      ⟨p,fire,rfl,ready,(formed inspect Γ x v dir t _).sound k checked⟩⟩
  · rintro ⟨v,dir,d,t⟩ ⟨present,used⟩
    dsimp only at present used
    obtain ⟨p,fire,rfl,ready,typed⟩ := (instance_iff ..).mp used
    have fired := (firing_iff ..).mpr ⟨p,fire,rfl,ready⟩
    obtain ⟨i,seen⟩ := (observed v dir).complete (_,t) fired
    obtain ⟨j,checked⟩ := (formed inspect Γ x v dir t _).complete typed
    refine ⟨max i j,fun k le => List.mem_flatMap.mpr ⟨v,present,List.mem_flatMap.mpr
      ⟨dir,by cases dir <;> simp,List.mem_map.mpr ⟨(_,t),List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩⟩⟩⟩
    · exact seen k ((Nat.le_max_left _ _).trans le)
    · exact checked k ((Nat.le_max_right _ _).trans le)

variable (notationLanguage R)

/-- The same finite table can be used repeatedly while both the
equation and object searches receive increasing bounds. -/
def answers := ResolvedEquations.search notationLanguage R (readings inspect env Γ x)

theorem answers_sublist (k : Nat) :
    List.Sublist ((answers notationLanguage R inspect env Γ x k).map erase)
      (ResolvedEquations.answers notationLanguage R env Γ.length x k) := by
  simp only [answers,ResolvedEquations.answers,search,List.map_flatMap]
  exact List.Sublist.flatMap_right _ (fun _ _ => readings_sublist ..)

theorem answers_exact :
    Enumerates (answers notationLanguage R inspect env Γ x) (fun z =>
      ∃ D : Tables notationLanguage R, z.1 ∈ D.equations ∧
        Instance z.1 z.2.1 judge Γ x z.2.2.2 z.2.2.1 env
          D.language (equivalentSetoid env D.language)) := by
  apply search_exact notationLanguage R (readings_exact inspect env Γ x)
  rintro C D inside z ⟨present,f,reading,typed,used⟩
  obtain ⟨advance,_⟩ := inside.extension env
  obtain ⟨⟨ws,ran⟩,replace⟩ := used.guards
  exact ⟨inside.1 present,f,reading,typed,replace _ ⟨_,advance.ports advance.conversion ws ran⟩⟩

/-- Conditions can use conversions proved with different readings
of the very same declaration. Only finitely many are needed, and
moving them into one table preserves the submitted substitution. -/
theorem answers_iff (v : Visit notationLanguage R) (dir : Orientation) (d : Receipt) (t : Pattern) :
    (∃ k, (v,dir,d,t) ∈ answers notationLanguage R inspect env Γ x k) ↔
      ∃ D : Tables notationLanguage R, v ∈ D.equations ∧
        Instance v dir judge Γ x t d env D.language (equality notationLanguage R env) := by
  have found := answers_exact notationLanguage R inspect env Γ x
  constructor
  · rintro ⟨k,seen⟩
    obtain ⟨D,present,f,reading,typed,used⟩ := found.sound k _ seen
    obtain ⟨⟨ws,ran⟩,replace⟩ := used.guards
    refine ⟨D,present,f,reading,typed,replace _ ⟨ws,?_⟩⟩
    exact (EquationClosure.conditions ws ran).weaken (fun _ _ h => ⟨D,h⟩)
  · rintro ⟨D,present,f,reading,typed,used⟩
    obtain ⟨⟨ws,ran⟩,replace⟩ := used.guards
    obtain ⟨pairs,seen,again⟩ := EquationClosure.conditions ws ran
    obtain ⟨E,kept,available⟩ := support notationLanguage R env D pairs seen
    obtain ⟨advance,_⟩ := kept.extension env
    obtain ⟨k,later⟩ := found.complete (v,dir,d,t)
      ⟨E,kept.1 present,f,reading,typed,replace _
        ⟨_,advance.ports (fun _ _ h => h) ws (again (equivalentSetoid env E.language) available)⟩⟩
    exact ⟨k,later k le_rfl⟩

#print axioms projection
#print axioms emitted_exact
#print axioms readings_exact
#print axioms answers_sublist
#print axioms answers_exact
#print axioms answers_iff

end Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations.Use
